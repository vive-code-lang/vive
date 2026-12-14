"""Place one invocation marker before both physical worker frames."""


def rewrite(src):
    sites = list(src.trace("parallel"))
    for _, row in src.skipped_calls:
        if row[0].text != "parallel" or not {"(", "|"}.issubset(t.text for t in row):
            continue
        sites.append((row[0].start, "parallel"))
        for a, b in zip(row, row[1:]):
            if a.text in {"parallel", "|"} and b.text == "invoke":
                sites.append((b.start, "invoke"))
    for pos, word in sites:
        end = pos + len(word)
        if src.text[pos:end] != word:
            src.review(pos, "use invoke parallel before the two worker frames")
        elif word == "parallel":
            src.replace(pos, pos, "invoke ")
        else:
            if src.text.startswith(" ", end):
                end += 1
            src.replace(pos, end, "")
