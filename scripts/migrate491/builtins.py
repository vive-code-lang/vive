"""Lowercase the draft word conversion without renaming a user's Word."""


def rewrite(src):
    sites = set(map(tuple, src.trace("builtins")))
    if not sites:
        return
    names = {t.start: t.end for t in src.tokens if t.text in ("Word", "`Word`")}
    for offset, builtin in sorted(sites):
        if not builtin:
            continue
        if (offset, False) in sites:
            src.review(offset, "Word names different declarations across expansions")
        elif offset in names:
            src.replace(offset, names[offset], "word")
        else:
            src.review(offset, "spell the generated Word conversion as word")
