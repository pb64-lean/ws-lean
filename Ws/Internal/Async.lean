module

public import Std.Async.Timer
public import Std.Sync.CancellationToken

public section

namespace Ws.Internal

open Std.Async

/-- Select a retained task. Its owner remains responsible for joining or
cancelling the task when a different case wins. -/
def asyncTaskSelector (task : AsyncTask α) : Selector α := {
  tryFn := do
    if ← IO.hasFinished task then some <$> Async.ofAsyncTask task else pure none
  registerFn := fun waiter => do
    BaseIO.chainTask task (sync := true) fun result =>
      waiter.race (pure ()) fun promise => promise.resolve result
  unregisterFn := pure ()
}

/-- Wait for settlement, including failure. Only the owner consumes the result. -/
def waitTaskWithin (task : AsyncTask α) (timeoutMs : Nat)
    (cancellation? : Option Std.CancellationToken := none) : Async Bool := do
  if ← IO.hasFinished task then return true
  if timeoutMs == 0 then return false
  let settled : AsyncTask Unit := Task.map (sync := true) (fun _ => .ok ()) task
  let timer ← Selector.sleep (Std.Time.Millisecond.Offset.ofNat timeoutMs)
  let cases := #[
    Selectable.case (asyncTaskSelector settled) fun _ => pure true,
    Selectable.case timer fun _ => pure false]
  match cancellation? with
  | none => Selectable.one cases
  | some token => Selectable.one (cases.push (.case token.selector fun _ => pure false))

/-- A deadline whose wakeup does not need a free worker. The owner must stop
the timer and check the absolute deadline when committing the result. -/
structure DeadlineRace (α : Type) where
  task : AsyncTask α
  timer : Std.Internal.UV.Timer
  ready : Task (Option Unit)

def DeadlineRace.start (deadlineMs : Nat) (launch : IO (AsyncTask α)) :
    IO (DeadlineRace α) := do
  let ready ← IO.Promise.new
  let timer ← Std.Internal.UV.Timer.mk (deadlineMs - (← IO.monoMsNow)).toUInt64 false
  -- The synchronous callbacks may run on the event loop. Only signal here,
  -- leaving cleanup and any user code to the dedicated owner of the race.
  let tick ← timer.next
  BaseIO.chainTask tick.result? (sync := true) fun _ => ready.resolve ()
  let task ← try launch catch error =>
    timer.stop
    throw error
  BaseIO.chainTask task (sync := true) fun _ => ready.resolve ()
  return { task, timer, ready := ready.result? }

end Ws.Internal
