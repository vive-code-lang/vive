"""Count exact frozen Surface forms; no compiler, runtime or model invocation."""
import argparse
import hashlib
import importlib.metadata
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[3]
HERE = 'surface/tests/pattern-scope-composition/'
FIXTURE = 'bae5e3e6db2268b8f00e66564a53c9bc45af5815'


def measure():
    import tiktoken
    version = importlib.metadata.version('tiktoken')
    if version != '0.12.0':
        raise ValueError('use the recorded tiktoken 0.12.0 installation')
    files = {}

    def source(relative):
        path = ROOT / HERE / relative
        raw = subprocess.check_output(['git', 'show', FIXTURE + ':' + HERE + relative], cwd=ROOT)
        if path.resolve() != path or path.read_bytes() != raw:
            raise ValueError('frozen source changed: ' + relative)
        files[relative] = dict(path=HERE + relative, bytes=len(raw),
            blob=hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest())
        return raw.decode('utf-8')

    provider = source('providers/reader.vive')
    rows = []
    for policy in ('keep', 'replace'):
        pattern = source('sources/reader/' + policy + '.vive')
        control = source('sources/reader-match/' + policy + '.vive')
        counts = {}
        for name in ('cl100k_base', 'o200k_base'):
            encoder = tiktoken.get_encoding(name)
            count = lambda text: len(encoder.encode(text, disallowed_special=()))
            counts[name] = dict(pattern_root=count(pattern), explicit_match_root=count(control),
                provider_alone=count(provider), pattern_with_provider=count(pattern + provider),
                explicit_match_with_provider=count(control + provider))
        rows.append(dict(policy=policy, counts=counts))
    return dict(schema='pattern-scope-source-form-counts/1', fixture_revision=FIXTURE,
        tiktoken=version, encodings=['cl100k_base', 'o200k_base'], files=list(files.values()), rows=rows,
        accounting='Exact complete Source text followed immediately by exact Core Reader provider text; '
            'tokenize each joined stream, not a sum of independently tokenized fragments.',
        classification='Informed Surface-to-Surface source-form comparison; two policy spellings, not independent tasks.',
        limits=['All Source declarations, called helpers and unused helper are counted.',
            'Core provider is shared and counted once in each joined treatment; this is not direct-Core authoring.',
            'Host implementation, adapter, observer, transport, SDK, teaching, context, replies and repairs are uncounted.',
            'No model usage, whole-agent, minimum2x, compile-time, execution-speed or deployment-size result.'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', type=Path)
    args = parser.parse_args()
    value = measure()
    if args.check is not None:
        if json.loads(args.check.read_text()) != value:
            raise ValueError('recorded source counts differ')
        print('passed exact frozen source-form counts')
        return
    text = json.dumps(value, indent=2) + '\n'
    if args.output is not None:
        args.output.write_text(text)
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
