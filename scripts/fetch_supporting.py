#!/usr/bin/env python3
"""Deeper primary references for the original reference languages; not extra inventory entries."""
import concurrent.futures
import json
from pathlib import Path
from fetch_sources import fetch

REFERENCES = [
    (1, 'C ABI as implementation contract', 'https://clang.llvm.org/docs/UsersManual.html'),
    (3, 'CPython extension boundary', 'https://docs.python.org/3/extending/extending.html'),
    (4, 'Clang compiler tooling and diagnostics', 'https://clang.llvm.org/docs/Tooling.html'),
    (10, 'Go garbage collector runtime tradeoffs', 'https://go.dev/doc/gc-guide'),
    (11, 'Swift actor isolation and reentrancy', 'https://raw.githubusercontent.com/swiftlang/swift-evolution/main/proposals/0306-actors.md'),
    (11, 'Swift ARC and strong reference cycles', 'https://raw.githubusercontent.com/swiftlang/swift-book/main/TSPL.docc/LanguageGuide/AutomaticReferenceCounting.md'),
    (18, 'Rust borrowing rules', 'https://doc.rust-lang.org/reference/expressions/operator-expr.html#borrow-operators'),
    (18, 'Rust forget and destructor limits', 'https://doc.rust-lang.org/core/mem/fn.forget.html'),
    (43, 'TypeScript declaration-file API summaries', 'https://www.typescriptlang.org/docs/handbook/declaration-files/introduction.html'),
    (81, 'Mojo manual and implementation scope', 'https://docs.modular.com/mojo/manual/'),
]


def main():
    records = [dict(number=1001+i, url=url, inventory_entry=n, topic=topic) for i,(n,topic,url) in enumerate(REFERENCES)]
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        results = list(pool.map(fetch, records))
    for original,result in zip(records,results):
        result.update(inventory_entry=original['inventory_entry'],topic=original['topic'],role='supporting reference, not inventory item')
    dest=Path(__file__).resolve().parents[1]/'docs/vive/data/supporting-sources.json'
    dest.write_text(json.dumps(results,indent=2)+'\n')
    for result in results:print(result['inventory_entry'],result['topic'],result['status'],result.get('text_characters',0))


if __name__=='__main__':main()
