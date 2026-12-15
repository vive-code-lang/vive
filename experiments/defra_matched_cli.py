"""Compare one sibling posting history on stock and installed Rust CLIs."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
from shutil import copytree
import subprocess

from defra_compare_duplicate_roles import check
from defra_duplicate_history import CORPUS, exercise
from defra_rust_duplicate_label import create_index, list_index, physical


def history(cli, stock, corpus, out):
    catalog, exits, fetches, reads = exercise(
        'rust', cli, corpus, out, create_index=create_index, list_index=list_index,
        checkpoint=lambda store, dest: copytree(store / 'data', dest / 'data'))
    initial, final = reads['first-reopen'], reads['second-reopen-ordered']
    postings, controls = physical(stock, out, initial, final)
    if cli != stock:
        logs = out / 'installed-dumps'
        logs.mkdir()
        own, _ = physical(cli, out, initial, final, logs=logs)
        if own != postings:
            raise ValueError('stock and installed dumps differ on the same closed stores')
    with cli.open('rb') as binary:
        digest = file_digest(binary, 'sha256').hexdigest()
    result = dict(status='observed', engine_sha256=digest, corpus_revision=CORPUS,
                  server_exits=exits, index_fetches=fetches, sole_index=catalog, reads=reads,
                  closed_store_observations=postings, rejected_in_memory_controls=controls)
    check(result, 'rust')
    (out / 'report.json').write_text(json.dumps(result, indent=2) + '\n')
    return result


def run(port, stock, installed, out):
    corpus = out / 'oracle'
    corpus.mkdir(parents=True)
    for name in ('http_replication.py', 'indexed_reopen_stock.py', 'rust_index_postings.py'):
        blob = f'{CORPUS}:ports/defradb/tests/upstream/{name}'
        (corpus / name).write_bytes(subprocess.check_output(['git', '-C', port, 'show', blob]))
    a = history(stock, stock, corpus, out / 'stock')
    b = history(installed, stock, corpus, out / 'installed')
    print('Both CLIs matched the expected roles in six reads and two closed stores.')
    print('Literal IDs and rows match', a['reads'] == b['reads'])
    print('Posting and reverse-key renderings match',
          a['closed_store_observations'] == b['closed_store_observations'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('port', type=Path, help='Vive DefraDB repository containing the pinned corpus')
    parser.add_argument('stock', type=Path, help='stock Rust CLI')
    parser.add_argument('installed', type=Path, help='installed CLI from the same upstream revision and build profile')
    parser.add_argument('out', type=Path, help='new scratch directory')
    args = parser.parse_args()
    run(args.port, args.stock.resolve(), args.installed.resolve(), args.out.resolve())
