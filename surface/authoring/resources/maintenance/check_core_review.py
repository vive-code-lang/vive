"""Exercise fixed Core correspondence using actual read-only Git and controlled faults.

Loads only selected assignments/functions through AST; no grader, compiler,
provider or historical receiver executes. These controls establish no native proof.
"""
import ast
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[4]
SOURCE = Path(__file__).with_name('prepare.py')
BUILD = 'ab2abe19561b66705c342876053edaedc9932f82'
TREE = 'aadd25d10ead975422d681ae5c2f12dcfaaf6209'

def need(value, message):
    if not value:
        raise ValueError(message)

def actual_git(*args):
    result = subprocess.run(['git', *args], cwd=ROOT, capture_output=True, timeout=30)
    need(result.returncode == 0 and not result.stderr, 'read-only fixture Git failed')
    return result.stdout

constants = {'BUILD_APPROVAL', 'CORE_REVIEW_GIT', 'CORE_REVIEW_PATH',
             'REVIEWED_CORE_TREE', 'CORE_DOCS'}
module = ast.parse(SOURCE.read_bytes())
nodes = [node for node in module.body if
         (isinstance(node, ast.FunctionDef) and node.name == 'core_correspondence') or
         (isinstance(node, ast.Assign) and len(node.targets) == 1 and
          isinstance(node.targets[0], ast.Name) and node.targets[0].id in constants)]
need(len(nodes) == len(constants)+1, 'changed correspondence source boundary')
namespace = dict(json=json, need=need)
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(SOURCE), 'exec'), namespace)
SOURCE_BASE = actual_git('rev-parse', 'HEAD').decode().strip()
REVISION = namespace['CORE_REVIEW_GIT']
GRADER = SimpleNamespace(BUILD=BUILD, TREE=TREE)

class Recorder:
    def __init__(self, out):
        self.out = out
        out.mkdir()
        self.files = []

    def retain(self, path, text, **facts):
        need(type(text) is str, 'receiver retain requires UTF8 text')
        need(path.parent == self.out, 'retention escaped test directory')
        with path.open('x', encoding='utf-8', newline='') as stream:
            stream.write(text)
        self.files.append((path, facts))

review_query = ('show', namespace['CORE_REVIEW_GIT']+':'+namespace['CORE_REVIEW_PATH'])

def faulty_git(kind):
    def query(*args):
        if kind == 'missing-review' and args == review_query:
            raise ValueError('missing fixed review')
        raw = actual_git(*args)
        if kind == 'wrong-review' and args == review_query:
            value = json.loads(raw)
            value['correspondence']['build_approval_git'] = '0'*40
            return json.dumps(value).encode()
        if kind == 'third-path' and args[0] == 'diff':
            return raw+b'core/std/unreviewed.vive\n'
        if kind == 'before-blob' and args == ('rev-parse', BUILD+':core/spec/SPEC.md'):
            return b'0'*40+b'\n'
        if kind == 'after-blob' and args == ('rev-parse', REVISION+':core/spec/SPEC.html'):
            return b'0'*40+b'\n'
        if kind == 'unknown-current' and args == ('rev-parse', REVISION+':core'):
            return b'f'*40+b'\n'
        if kind == 'wrong-build-tree' and args == ('rev-parse', BUILD+':core'):
            return b'f'*40+b'\n'
        return raw
    return query

results = []
with tempfile.TemporaryDirectory(prefix='vive-core-review-controls-') as temporary:
    root = Path(temporary)
    for name, revision, basis in [('historical', BUILD, 'exact-build-tree'),
                                 ('reviewed', REVISION, 'fixed-two-doc-editorial-review')]:
        namespace['git'] = actual_git
        recorder = Recorder(root/name)
        value = namespace['core_correspondence'](recorder, GRADER, revision)
        need(value['basis'] == basis and value['actual_build_revision'] == BUILD and
             value['actual_build_core_tree'] == TREE, 'actual build relabelled')
        need(len(recorder.files) == (name == 'reviewed'), 'wrong review retention')
        if recorder.files:
            need(recorder.files[0][0].read_bytes() == actual_git(*review_query),
                 'fixed review text changed during retention')
        results.append(dict(case=name, status='passed'))
    controls = [('missing-review', 'missing fixed review'),
                ('wrong-review', 'fixed Core editorial review differs'),
                ('third-path', 'Core delta exceeds two reviewed docs'),
                ('before-blob', 'Core editorial blob differs'),
                ('after-blob', 'Core editorial blob differs'),
                ('unknown-current', 'unreviewed current Core tree'),
                ('wrong-build-tree', 'actual build tree pin differs')]
    for name, reason in controls:
        namespace['git'] = faulty_git(name)
        recorder = Recorder(root/name)
        try:
            namespace['core_correspondence'](recorder, GRADER, REVISION)
        except ValueError as error:
            need(reason in str(error) and recorder.files == [], 'wrong causal refusal')
        else:
            raise ValueError('accepted controlled bad correspondence: '+name)
        results.append(dict(case=name, status='rejected', reason=reason))
print(json.dumps(dict(status='passed-fixed-Core-correspondence-controls',
                     base_revision=SOURCE_BASE, reviewed_revision=REVISION, controls=results,
                     scope='Actual read-only Git with controlled query faults; AST-selected correspondence only. No compiler, grader, model or native target executed.'), sort_keys=True))
