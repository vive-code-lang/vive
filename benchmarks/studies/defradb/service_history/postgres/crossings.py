"""Exchange one measured function or byte read between two issued Rust modules."""
CONTROLS = {
    "after-selected-scan": ("after", "selected", "fn vive_worker_0<"),
    "after-previous-scan": ("after", "previous", "fn vive_worker_0<"),
    "selected-after-scan": ("selected", "after", "fn vive_worker_0<"),
    "after-before-equality": ("after", "before", "fn vive_worker_1<"),
    "before-after-equality": ("before", "after", "fn vive_worker_1<"),
    "after-before-entry": ("after", "before", "pub fn evaluate"),
    "before-after-entry": ("before", "after", "pub fn evaluate"),
    "after-before-delimiter-read": ("after", "before", "delimiter read"),
    "before-after-delimiter-read": ("before", "after", "delimiter read"),
    "after-before-event-read": ("after", "before", "event read"),
    "before-after-event-read": ("before", "after", "event read"),
}
ENTRY_READS = {"delimiter read": "v5 = u64::from(", "event read": "v9 = u64::from("}


def crossing(exports, role):
    base, donor, signature = CONTROLS[role]
    original = (exports / (base + ".rs")).read_text()
    replacement = (exports / (donor + ".rs")).read_text()

    def function(text):
        if signature in ENTRY_READS:
            entry = text.index("pub fn evaluate")
            at = text.index(ENTRY_READS[signature], entry)
            return slice(text.rfind("\n", entry, at) + 1, text.index("\n", at))
        start = text.index(signature)
        end = text.find("\n#[allow(", start)
        return slice(start, len(text) if end == -1 else end)

    scope = function(original)
    return original[:scope.start] + replacement[function(replacement)] + original[scope.stop:]

