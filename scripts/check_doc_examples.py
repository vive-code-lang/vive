"""Check Vive programs and run shell examples marked in the Markdown guides."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from markdown.extensions.fenced_code import FencedBlockPreprocessor

from documentation import ROOT, documentation_sources


FENCE = FencedBlockPreprocessor.FENCED_BLOCK_RE
MARKER = re.compile(r'^<!-- vive:(run|check)(?: exit=(\d+))? -->[ \t]*$', re.MULTILINE)


def markers(source):
    """Skip fenced quotations of the marker, including in the authoring guide."""
    start = 0
    for fence in FENCE.finditer(source):
        yield from MARKER.finditer(source, start, fence.start())
        start = fence.end()
    yield from MARKER.finditer(source, start)


def comparable(output, language):
    if language == 'json':
        return json.dumps(json.loads(output), sort_keys=True)
    return output


def run_example(source, action, expected_status, env):
    block = FENCE.match(source)
    language = 'vive' if action == 'check' else 'sh'
    if not block or block['lang'] != language:
        raise ValueError(f'expected a fenced {language} block after <!-- vive:{action} -->')
    if action == 'check':
        with tempfile.NamedTemporaryFile(dir=env['TMPDIR'], suffix='.vive', delete=False) as file:
            file.write(block['code'].encode())
        command = ['./vive', 'check', file.name]
    else:
        command = ['sh', '-ec', block['code']]
    expected = FENCE.match(source[block.end():].lstrip())
    result = subprocess.run(
        command, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
    )
    if result.returncode != expected_status:
        raise ValueError(
            f'expected exit status {expected_status}, received {result.returncode}\n{result.stdout}'
        )
    if expected and expected['lang'] in ('json', 'text'):
        language = expected['lang']
        if comparable(result.stdout, language) != comparable(expected['code'], language):
            raise ValueError(f'expected\n{expected["code"]}received\n{result.stdout}')


def check_guide(path):
    source = path.read_text(encoding='utf-8')
    if not MARKER.search(source):
        return 0
    count = 0
    with tempfile.TemporaryDirectory(prefix='vive-example-') as scratch:
        env = {**os.environ, 'TMPDIR': scratch}
        for marker in markers(source):
            line = source.count('\n', 0, marker.start()) + 1
            location = f'{os.path.relpath(path, ROOT)}:{line}'
            try:
                run_example(source[marker.end():].lstrip(), marker[1], int(marker[2] or 0), env)
            except ValueError as error:
                raise SystemExit(f'{location}: {error}') from error
            count += 1
            print(f'Passed {location}')
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('guides', type=Path, nargs='*', help='Markdown files to exercise')
    args = parser.parse_args()
    guides = args.guides or documentation_sources()
    count = sum(check_guide(path) for path in guides)
    if not count:
        raise SystemExit('No marked examples found in the selected guides.')
    print(f'{count} documentation examples passed.')


if __name__ == '__main__':
    main()
