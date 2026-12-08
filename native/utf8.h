#ifndef WS_UTF8_H
#define WS_UTF8_H

#include <lean/lean.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

// Borrow all explicit input bytes. Return exactly ByteArray.validateUTF8 as
// an unboxed Lean Bool (0 or 1); no input writes, RC, allocation or String.
LEAN_EXPORT uint8_t ws_byte_array_validate_utf8(b_lean_obj_arg bytes);

// Borrow bytes and clamp the unboxed USize offset. Return size on strict
// suffix success; otherwise clamped start + the saved ASCII prefix length.
// No input writes/RC/allocation. The failed core's advanced pos is not progress.
LEAN_EXPORT size_t ws_byte_array_validated_utf8_prefix_end(b_lean_obj_arg bytes, size_t offset);

#ifdef __cplusplus
}
#endif
#endif
