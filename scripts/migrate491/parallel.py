"""Place one invocation marker before both physical worker frames."""


def rewrite(src):
    for pos, word in src.trace("parallel"):
        end = pos + len(word)
        if src.text[pos:end] != word:
            src.review(pos, "use invoke parallel before the two worker frames")
        elif word == "parallel":
            src.replace(pos, pos, "invoke ")
        else:
            if src.text.startswith(" ", end):
                end += 1
            src.replace(pos, end, "")
