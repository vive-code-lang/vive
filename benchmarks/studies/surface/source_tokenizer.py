"""Count each historical document separately in the selected tokenizer environment."""
from benchmarks.tokenizer import load_tokenizer


def count_documents(groups):
    tokenizer = load_tokenizer()
    if tokenizer.__version__ != "0.12.0":
        raise SystemExit("These original accounts use tiktoken 0.12.0.")
    counts = {}
    for name in ("cl100k_base", "o200k_base"):
        encoding = tokenizer.get_encoding(name)
        counts[name] = {label: sum(len(encoding.encode(part, disallowed_special=())) for part in parts)
                        for label, parts in groups.items()}
    return counts
