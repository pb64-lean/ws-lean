#include <lean/lean.h>
#include "byte_array_utf8.h"
#include <string.h>

/* These runtime entry points are exported but are not declared by lean.h in
 * the pinned toolchain. Their declarations match the generated String.toUTF8
 * and ByteArray.copySlice ABI. src is borrowed; dest is consumed. */
LEAN_EXPORT lean_obj_res lean_string_to_utf8(b_lean_obj_arg text);
LEAN_EXPORT lean_obj_res lean_byte_array_copy_slice(
    b_lean_obj_arg src, lean_obj_arg src_offset, lean_obj_arg dest,
    lean_obj_arg dest_offset, lean_obj_arg length, uint8_t exact);

/* Reference: out ++ text.toUTF8. text remains borrowed on every path. */
LEAN_EXPORT lean_obj_res ws_byte_array_append_utf8(
    lean_obj_arg out, b_lean_obj_arg text) {
    assert(lean_is_sarray(out) && lean_sarray_elem_size(out) == 1);
    assert(lean_is_string(text));
    size_t size = lean_sarray_size(out);
    size_t capacity = lean_sarray_capacity(out);
    size_t length = lean_string_size(text) - 1;
    assert(size <= capacity);

    /* Both objects own their inline byte storage and have different runtime
     * types. For safe Lean inputs these ranges cannot overlap. The subtraction
     * guard proves size + length fits in the existing allocated capacity, so
     * the addition cannot wrap. No terminator is copied into the ByteArray. */
    if (lean_is_exclusive(out) && length <= capacity - size) {
        memcpy(lean_sarray_cptr(out) + size, lean_string_cstr(text), length);
        lean_sarray_set_size(out, size + length);
        return out;
    }

    /* Keep the existing runtime responsible for growth, copy-on-write,
     * allocation-size checks and its error behavior. This is exactly the
     * String.toUTF8 + ByteArray.fastAppend path (exact = false), not a second
     * implementation of its capacity policy. */
    lean_object *bytes = lean_string_to_utf8(text);
    lean_object *result = lean_byte_array_copy_slice(
        bytes, lean_box(0), out, lean_byte_array_size(out),
        lean_byte_array_size(bytes), 0);
    lean_dec_ref(bytes);
    return result;
}
