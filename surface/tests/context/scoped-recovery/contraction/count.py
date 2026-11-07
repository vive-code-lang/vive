"""Count fixed source objects offline; no compiler, process or network access."""
import argparse
import hashlib
import importlib.metadata
import json
from pathlib import Path
import sys


def need(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    here = Path(__file__).resolve().parent
    selected_raw = (here / 'selection.json').read_bytes()
    selected = json.loads(selected_raw)
    texts = {}
    for name, row in selected['inputs'].items():
        raw = (root / row['path']).read_bytes()
        need(len(raw) == row['bytes'] and blob(raw) == row['blob'],
             'selected source changed: ' + name)
        texts[name] = raw.decode('utf-8')

    attempts = []

    def audit(event, unused):
        if event in {'socket.connect', 'socket.getaddrinfo', 'subprocess.Popen',
                     'os.system', 'os.posix_spawn', 'os.exec'}:
            attempts.append(event)
            raise RuntimeError('offline source screen refused ' + event)

    sys.addaudithook(audit)
    version = importlib.metadata.version('tiktoken')
    need(version == '0.12.0', 'use the existing pinned tokenizer; no install fallback')
    import tiktoken
    rows = []
    for name in ('cl100k_base', 'o200k_base'):
        encoding = tiktoken.get_encoding(name)

        def count(text):
            return len(encoding.encode(text, disallowed_special=()))

        for edition in ('main', 'wrapper9'):
            values = {}
            for arm in ('original', 'A', 'Core'):
                program = texts[arm + '-' + edition]
                frame = '// file: client.vive\n' + program + '\n// file: provider.vive\n' + texts['provider']
                values[arm] = dict(program=count(program),
                                   whole_client_provider=count(frame))
            rows.append(dict(encoding=name, edition=edition, counts=values,
                A_Core_ratio=values['A']['whole_client_provider'] / values['Core']['whole_client_provider'],
                body_tokens=dict(original=count(texts['original-body']), A=count(texts['A-body']))))
    need(not attempts, 'forbidden operation attempted')
    result = dict(status='offline-source-proxy-only-unrun-candidate',
        selection_blob=blob(selected_raw), tokenizer_version=version, rows=rows,
        forbidden_attempts=attempts,
        limits='No language admission, Core/native run, model usage or complete task-cost result.')
    with args.output.open('x', encoding='utf-8') as stream:
        stream.write(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
