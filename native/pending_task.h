#ifndef WS_LEAN_PENDING_TASK_H
#define WS_LEAN_PENDING_TASK_H

#include <lean/lean.h>

/* The caller must prevent task completion for the duration of this call. */
LEAN_EXPORT uint8_t ws_pending_task_cancelled(b_lean_obj_arg task);

#endif
