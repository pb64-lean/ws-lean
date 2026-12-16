#include "pending_task.h"

/* Lean 4.35 exposes IO.checkCanceled only for the running task. IO.cancel
 * sets this atomic flag without waking a suspended task. Each pending send
 * or receive unregisters under the shared mutex before returning, so the
 * watcher cannot race deallocation of m_imp. */
LEAN_EXPORT uint8_t ws_pending_task_cancelled(b_lean_obj_arg task) {
    if (!task || lean_is_scalar(task) || !lean_is_task(task)) return 0;
    lean_task_imp *imp = lean_to_task(task)->m_imp;
    if (!imp) return 0;
    return imp->m_canceled;
}
