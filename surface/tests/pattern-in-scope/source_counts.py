"""Count complete frozen Source forms without compiling or executing them."""
import argparse
import importlib.metadata
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[3]
HERE = 'surface/tests/pattern-in-scope/'
BASE = '6e5e919bb606f3e077a5bf39064daff8a24f441d'
ADDITIONS = 'e7a1f0930b4b80114d247baf059f9fe0b2097466'


def measure():
    import tiktoken
    version = importlib.metadata.version('tiktoken')
    if version != '0.12.0':
        raise ValueError('use the recorded tiktoken 0.12.0 installation')
    files = {}

    def source(revision, relative):
        path = ROOT / HERE / relative
        raw = subprocess.check_output(['git', 'show', revision + ':' + HERE + relative], cwd=ROOT)
        if path.resolve() != path or path.read_bytes() != raw:
            raise ValueError('frozen source changed: ' + relative)
        identity = subprocess.check_output(
            ['git', 'rev-parse', revision + ':' + HERE + relative], cwd=ROOT).decode().strip()
        files[relative] = dict(path=HERE + relative, revision=revision, bytes=len(raw), blob=identity)
        return raw.decode('utf-8')

    base = json.loads(source(BASE, 'cases.json'))
    additions = json.loads(source(ADDITIONS, 'additions/cases.json'))
    provider = source(BASE, 'provider.vive')
    primary = dict(id='main', sources={policy: {treatment: paths[policy]
        for treatment, paths in base['sources'].items()} for policy in base['policies']})
    rows = []
    for shape in [primary, *additions['shapes']]:
        revision = BASE if shape['id'] == 'main' else ADDITIONS
        for policy, treatments in shape['sources'].items():
            values = {treatment: source(revision, relative) for treatment, relative in treatments.items()}
            counts = {}
            for name in ('cl100k_base', 'o200k_base'):
                encoder = tiktoken.get_encoding(name)
                def count(text):
                    return len(encoder.encode(text, disallowed_special=()))
                counts[name] = {treatment: dict(complete_Source=count(text),
                    Source_plus_provider=count(text + provider)) for treatment, text in values.items()}
            rows.append(dict(shape=shape['id'], policy=policy, counts=counts))
    return dict(schema='same-function-pattern-source-screen/1', tiktoken=version,
        base_freeze=BASE, additive_freeze=ADDITIONS, files=list(files.values()), rows=rows,
        accounting='Exact complete Source followed immediately by exact shared Core provider text; '
            'tokenize each joined stream, not a sum of independently tokenized fragments.',
        classification='Informed Surface-to-Surface source-form screen; neither independent tasks '
            'nor runtime qualification.',
        limits=['All Source declarations and helper bodies count; common provider once per joined treatment.',
            'This is not direct-Core authoring; no fair strongest-Core control is counted.',
            'Host, transport, observer, SDK, teaching, tool, context, reply and repair costs are uncounted.',
            'No runtime equivalence, whole-agent, minimum2x, compile-speed or deployment-size result.'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', type=Path)
    args = parser.parse_args()
    value = measure()
    if args.check is not None:
        if json.loads(args.check.read_text()) != value:
            raise ValueError('recorded source-form counts differ')
        print('passed complete frozen Source counts')
        return
    text = json.dumps(value, indent=2) + '\n'
    if args.output is None:
        print(text, end='')
    else:
        with args.output.open('x') as stream:
            stream.write(text)


if __name__ == '__main__':
    main()
