"""Preserve physical calls and implicit tuple writes chosen by the draft reader."""


def rewrite(src):
    actions = {}
    for offset, binding in src.trace("calls"):
        if binding == "receiver":
            # Method selection supplies the procedure and its first argument.
            continue
        if isinstance(binding, str) and binding.startswith("call"):
            end = offset + len(binding)
            if src.text[offset:end] != binding or not src.text[end:end + 1].isspace():
                src.review(offset, "write the physical call as invoke followed by the target")
                continue
            policy = "" if binding == "call" else binding.removeprefix("call.") + " "
            src.replace(offset, end, policy + "invoke")
            continue
        if binding == "invoke":
            prefix = "invoke "
        else:
            names, known = zip(*binding)
            if any(known) and not all(known):
                src.review(offset, "declare the new places before binding " + ", ".join(names))
                continue
            prefix = ", ".join(names) + (" = " if all(known) else " := ")
        if actions.setdefault(offset, prefix) != prefix:
            src.review(offset, "expanded calls bind different result places")
    for offset, prefix in actions.items():
        src.replace(offset, offset, prefix)
