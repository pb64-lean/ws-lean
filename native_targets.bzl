"""Exact first-party native target identities in standalone/imported builds."""

def _canonical_native_label(value):
    label = str(Label(value))
    if label.startswith("@@//"):
        return label[2:]
    return label[1:] if label.startswith("@@") else label

WS_OWN_NATIVE_TARGETS = [
    _canonical_native_label("//native:byte_array_utf8"),
    _canonical_native_label("//native:lean_runtime_headers"),
    _canonical_native_label("//native:pending_task"),
    _canonical_native_label("//native:utf8"),
    _canonical_native_label("//native:ws_deflate_ffi"),
]
