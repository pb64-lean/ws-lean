#include "utf8.h"
#include <string.h>

// Lean v4.35.0 declares this exported C++ function in src/runtime/utf8.h.
// The installed lean/lean.h omits it, so keep this declaration in sync on upgrades.
namespace lean {
LEAN_EXPORT bool validate_utf8(uint8_t const * str, size_t size, size_t & pos, size_t & i);
}

// Shared bounded ASCII scan followed by strict runtime validation.
// Both entries borrow bytes without allocation, writes or ownership changes.
static inline uint8_t validate_range(const uint8_t *data, size_t size,
                                     size_t *ascii_prefix = nullptr) {
    size_t pos = 0;

    // Every increment keeps pos <= size. memcpy permits unaligned input;
    // load only complete words, never a terminator or bytes past the payload.
    while (size - pos >= sizeof(uint64_t)) {
        uint64_t word;
        memcpy(&word, data + pos, sizeof(word));
        if ((word & UINT64_C(0x8080808080808080)) != 0) break;
        pos += sizeof(word);
    }
    // Extend to the first high byte, including ASCII inside a failing word.
    // ASCII NUL/DEL are data and every skipped byte is a complete scalar.
    while (pos < size && (data[pos] & 0x80u) == 0) ++pos;
    // Save the ASCII boundary. Strict validation can advance past valid Unicode
    // before rejecting a later scalar. Null for full-array Bool validation.
    if (ascii_prefix != nullptr) *ascii_prefix = pos;
    if (pos == size) return 1;

    // The certified ASCII prefix supplies an exact boundary and initial count.
    // The original strict core validates the entire remaining suffix. Its
    // possibly advanced state/count on false is intentionally discarded.
    size_t count = pos;
    return lean::validate_utf8(data, size, pos, count) ? 1 : 0;
}

extern "C" LEAN_EXPORT uint8_t
ws_byte_array_validate_utf8(b_lean_obj_arg bytes) {
    assert(lean_is_sarray(bytes));
    return validate_range(lean_sarray_cptr(bytes), lean_sarray_size(bytes));
}

extern "C" LEAN_EXPORT size_t
ws_byte_array_validated_utf8_prefix_end(b_lean_obj_arg bytes, size_t offset) {
    assert(lean_is_sarray(bytes));
    const size_t size = lean_sarray_size(bytes);
    const size_t start = offset < size ? offset : size;
    size_t ascii_prefix = 0;
    const uint8_t valid = validate_range(lean_sarray_cptr(bytes) + start,
                                         size - start, &ascii_prefix);
    // ascii_prefix <= size-start, so addition is in range and cannot overflow.
    // On failure the incremental Lean decoder resumes at the first high byte.
    return valid ? size : start + ascii_prefix;
}
