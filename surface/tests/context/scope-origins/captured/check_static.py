"""Inspect draft source as data; never import or execute captured members."""
import argparse
import ast
import hashlib
import json
from pathlib import Path


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def require(value, message):
    if not value:
        raise ValueError(message)


def literal(node):
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mult):
        left, right = literal(node.left), literal(node.right)
        require(type(left) is int and type(right) is int, 'noninteger policy arithmetic')
        return left * right
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == 'dict':
        require(not node.args and all(item.arg is not None for item in node.keywords), 'policy dict shape')
        return {item.arg: literal(item.value) for item in node.keywords}
    return ast.literal_eval(node)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    packet = args.root / 'surface/tests/context/scope-origins/captured'
    closure = json.loads((packet / 'CLOSURE.json').read_bytes())
    worker_raw, policy_raw = (directory / 'worker.py').read_bytes(), (directory / 'profile_data.py').read_bytes()
    worker, policy = ast.parse(worker_raw), ast.parse(policy_raw)
    old = ast.parse((args.root / 'surface/tests/context/captured-bridge/worker.py').read_bytes())
    values = {}
    for node in policy.body:
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and type(node.value.value) is str:
            continue
        require(isinstance(node, ast.Assign) and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name), 'nonliteral policy statement')
        values[node.targets[0].id] = literal(node.value)
    require(values['COMPILER_OBJECTS'] == {r['module']: r['blob'] for r in closure['compiler']},
            'compiler approvals differ from frozen packet')
    require(values['QUERY_OBJECTS'] == {r['module']: r['blob'] for r in closure['query_helpers']},
            'historical helper approvals differ from frozen packet')
    require(len(values['COMPILER_OBJECTS']) == 39 and len(values['QUERY_OBJECTS']) == 2
            and values['CAPTURE_MEMBERS'] == 43, 'wrong conservative inventory')
    require(not {values['WORKER'], values['POLICY']} & set(values['COMPILER_OBJECTS'] | values['QUERY_OBJECTS']),
            'worker/policy source cannot approve itself')
    query = json.loads((packet / 'QUERY.json').read_bytes())
    require((values['ARTIFACT_BLOB'], values['ARTIFACT_BYTES'], values['RECORD_BLOB'],
             values['BUILD_REVISION'], values['BUILD_CORE_TREE']) ==
            (query['artifact']['blob'], query['artifact']['bytes'], query['build_record_blob'],
             query['build_revision'], query['Core_tree_at_build']), 'historical query candidate differs')
    envelope = json.loads((packet / 'ENVELOPE.json').read_bytes())
    require(values['LIMITS'] == envelope['request']['limits'], 'request limit ceilings differ')
    functions = {n.name: n for n in worker.body if isinstance(n, ast.FunctionDef)}
    old_functions = {n.name: n for n in old.body if isinstance(n, ast.FunctionDef)}
    unchanged = ['_integer_json', '_request', '_record', '_decode', '_canonical', '_blob']
    for name in unchanged:
        require(ast.dump(functions[name], include_attributes=False) ==
                ast.dump(old_functions[name], include_attributes=False), 'changed inherited helper: ' + name)
    imports = []
    for node in ast.walk(worker):
        if isinstance(node, ast.ImportFrom) and (node.module == 'surface' or node.module.startswith('surface.')):
            imports.append(dict(module=node.module, names=[r.name for r in node.names]))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            require(node.func.id not in {'__import__', 'eval', 'exec'}, 'dynamic execution in worker')
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            require(node.func.attr != 'import_module', 'dynamic import in worker')
    require(not any('frontend' in row['module'] for row in imports), 'frontend is outside this closure')
    authored = [row for row in imports if row['module'] == 'surface.compiler.authored_sites']
    require(authored == [dict(module='surface.compiler.authored_sites',
                             names=['AuthoredIndexError', 'index_scope_origins'])], 'wrong index import')
    roots = set()
    for row in imports:
        if row['module'] in {'surface.compiler', 'surface.tools'}:
            roots.update(row['module'] + '.' + name for name in row['names'])
        else:
            roots.add(row['module'])
    original_roots = set(json.loads((packet / 'CLOSURE-ALL-LITERAL.json').read_bytes())['roots'])
    require(roots - {values['POLICY']} == original_roots, 'draft changed frozen import roots')
    edges = {}
    for edge in closure['local_import_edges']:
        edges.setdefault(edge['source'], set()).add(edge['target'])
    reached, pending = set(), list(roots)
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name)
            pending.extend(edges.get(name, ()))
    compiler_names = {name for name in reached if name == 'surface.compiler' or name.startswith('surface.compiler.')}
    require(compiler_names == set(values['COMPILER_OBJECTS']), 'static literal compiler closure differs')
    report = dict(status='static-data-checks-pass', language_modules_imported_or_executed=0,
                  workers_queries_builds_reference_native_model_requests=0,
                  syntax=['worker.py', 'profile_data.py'], literal_policy_only=True,
                  compiler_members=39, helper_members=2, future_worker_policy=2,
                  configured_members=43, known_member_bytes=closure['known_member_bytes'],
                  predicted_loaded_members=closure['positive_loaded_prediction']['total_loaded'],
                  unchanged_inherited_helpers=unchanged, direct_surface_imports=imports,
                  direct_surface_roots=sorted(roots), full_static_compiler_closure=sorted(compiler_names),
                  source_objects=[dict(path=name, bytes=len(raw), blob=blob(raw)) for name, raw in
                                  [('worker.py', worker_raw), ('profile_data.py', policy_raw)]],
                  limits='Syntax and source-data consistency only; no executable approval or behavior qualification')
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print('PASS: syntax, fixed data, historical candidates, unchanged request/query helpers; no language execution')


if __name__ == '__main__':
    main()
