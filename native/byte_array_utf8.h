#ifndef WS_LEAN_BYTE_ARRAY_UTF8_H
#define WS_LEAN_BYTE_ARRAY_UTF8_H

#include <lean/lean.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Destination is consumed; String is borrowed through allocation/copy. */
LEAN_EXPORT lean_obj_res ws_byte_array_append_utf8(
    lean_obj_arg out, b_lean_obj_arg text);

#ifdef __cplusplus
}
#endif

#endif
