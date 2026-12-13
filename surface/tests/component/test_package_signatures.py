"""Package callable headers reuse checked definitions without returning their bodies."""
import copy
import json
import shutil
import subprocess
import unittest
from zipfile import ZIP_DEFLATED, ZipFile

if __name__ == "__main__":
    from pathlib import Path
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]))

from surface.tests.fixtures.packages import ROOT, PackageCase, workspace

PACKET = ROOT / 'surface/tests/queries/package-signatures'


class PackageSignatures(PackageCase):
    def projection(self, request, folder, expected=0):
        source, output = folder / 'request.json', folder / 'report.json'
        source.write_text(json.dumps(request))
        output.unlink(missing_ok=True)
        run = subprocess.run([ROOT / 'core/.lake/build/bin/packageCore', 'signature', source, output],
            capture_output=True, text=True, timeout=60)
        self.assertEqual(run.returncode, expected, run.stdout + run.stderr)
        return json.loads(output.read_text()) if expected == 0 else run.stderr

    def test_selecting_a_published_fragment_keeps_its_namesake_procedure(self):
        with workspace() as root:
            (root/'vive.toml').write_text('[package]\nlanguage="1"\nname="steps"\nversion="1"\ntemplates=["unit.vive"]\n')
            (root/'unit.vive').write_text('fragment step n:word\n  n += 1\nfn step x:word -> y:word = x\n')
            archive = root/'steps.vpkg'
            self.invoke(root, 'pack', root, '-o', archive)
            report = self.invoke(root, 'signature', archive, '--entry', 'step')
            for section in ('templates', 'signatures'):
                self.assertEqual([row['name'] for row in report[section]], ['step'])

    def test_public_physical_and_logical_entries_survive_pack(self):
        with workspace() as folder:
            source = shutil.copytree(ROOT / 'core/tests/integration/packages/mixed', folder / 'packet')
            rows = self.invoke(folder, 'signature', source)['signatures']
            self.assertEqual([r['name'] for r in rows], ['packet.accept', 'packet.valid'])
            physical, logical = rows
            self.assertEqual(physical['declaration']['file'], 'packets@1/client.vive')
            self.assertEqual(physical['frame']['err'], ['input:bytes', 'index:word'])
            self.assertEqual(logical['declaration'], {'file': 'packets@1/policy.vive', 'line': 2, 'column': 12})
            valid = self.invoke(folder, 'contract', source, '--entry', 'packet.valid')
            archive = folder / 'packet.vpkg'
            self.invoke(folder, 'pack', source, '-o', archive)
            shutil.rmtree(source)
            report = self.invoke(folder, 'signature', archive, '--entry', 'packet.accept')
            self.assertEqual(report['signatures'], [physical])
            report = self.invoke(folder, 'signature', archive, '--entry', 'packet.valid')
            self.assertEqual(report['signatures'], [logical])
            self.assertEqual(self.invoke(folder, 'contract', archive, '--entry', 'packet.valid'),
                             valid)
            missing = self.invoke(folder, 'run', archive, '--entry', 'packet.valid',
                                  '--inputs', 'hex:01', '0', expected=1)
            self.assertIn("--body 'packet.valid'", missing)

    def test_mixed_archive_keeps_public_names_and_private_body_selectors(self):
        with workspace() as folder:
            (folder / 'vive.toml').write_text('[package]\nlanguage="1"\nname="mix"\nversion="1"\nsources=["lib.vive"]\n'
                '[[module]]\nname="tags"\nsurface=["tags.vive"]\n[exports]\na="vive_a"\nb="vive_b"\n')
            (folder / 'tags.vive').write_text('module tags; pub a(n:word) -> word => n;')
            (folder / 'lib.vive').write_text('private record Scratch item:word derive zero\n'
                'private fn bump(n:word): word = n + 1\n'
                'fn a(n:word): word = bump(n)?\nfn b(n:word): word = bump(n)?\n')
            worker, = self.invoke(folder, 'calls', folder, '--entry', 'a')['nodes']['a']['calls']
            rows = self.invoke(folder, 'signature', folder)['signatures']
            self.assertEqual([row['name'] for row in rows], ['a', 'b', 'tags.a'])
            archive = folder / 'mix.vpkg'
            pack = ('pack', folder, '-o', archive, '--body', 'a')
            run = ('run', archive, '--entry', 'a', '--inputs', '5')
            self.invoke(folder, *pack)
            self.assertIn(worker, self.invoke(folder, *run, expected=1))
            self.invoke(folder, *pack, '--body', worker)
            self.assertEqual(self.invoke(folder, *run)['result'], 6)
            (folder / 'lib.vive').unlink()
            (folder / 'tags.vive').unlink()
            for row in rows:
                self.assertEqual(self.invoke(folder, 'signature', archive, '--entry', row['name'])['signatures'], [row])

    def test_package_frames_show_local_and_imported_nominals_with_their_anchors(self):
        with workspace() as folder:
            index = ROOT / 'examples/durable-kv/index'
            # The second query reads the imported type from the admitted package cache.
            for entry, receiver in [('index.erase', 'Index'), ('index.get', 'ref<Index>')]:
                row, = self.invoke(folder, 'signature', index, '--entry', entry)['signatures']
                self.assertEqual([p['type'] for p in row['parameters']], [receiver, 'bytes', 'wire.Utf8Key@packet'])
                self.assertIn(f'data:{receiver}', row['frame']['ok'])

    def test_physical_lanes_share_a_namespace_with_parameters_and_split_outputs(self):
        with workspace() as folder:
            (folder/'vive.toml').write_text('[package]\nlanguage="1"\nname="slots"\nversion="1"\n'
                '[[module]]\nname="sample"\ninterface="api.vive"\nsurface=["impl.vive"]\n')
            (folder/'api.vive').write_text(
                'module sample; pub domain N=0..10; pub record Pair { fst:N; snd:N; }\n'
                'sum Answer { Both(Pair,Pair), Missing }\n'
                'read(x:Pair,x_1:Pair)->Answer exits ok(x,x_1)=Both(x,x_1), err()=Missing;\n'
                'pub run(result0:Pair,result0_1:Pair)->N;\n')
            (folder/'impl.vive').write_text(
                'module sample; implements read(x,x_1) { return Both(x,x_1); }\n'
                'implements run(result0,result0_1) { match read(result0,result0_1) {\n'
                '  Both(left,right) => { return left.snd + right.fst; }\n'
                '  Missing => { return 0; } } }\n')
            result = self.invoke(folder, 'run', folder, '--entry', 'sample.run', '--inputs', '1', '2', '3', '4')
            self.assertEqual(result['result'], 5)

    def test_shared_exit_lanes_refine_their_actual_core_positions(self):
        with workspace() as folder:
            (folder/'vive.toml').write_text('[package]\nlanguage="1"\nname="slots"\nversion="1"\n'
                '[[module]]\nname="sample"\ninterface="api.vive"\ncore=["body.vive"]\n')
            (folder/'api.vive').write_text(
                'module sample; pub domain N=0..9; pub record Pair { fst:N; snd:N; }\n'
                'pub sum Answer { Good(Pair,N), Bad(Pair) }\n'
                'pub read(flag:Bool)->Answer exits ok(x,z)=Good(x,z), err(x_1)=Bad(x_1);')
            # Bad uses the second lane of Good's pair and the last formal.
            body = ('implements read in flag left? shared? extra? last?\n'
                    '  eq flag 1 -> yes no\nyes:\n'
                    '  set left 1\n  set shared 2\n  set extra 0\n  return ok\n'
                    'no:\n  set shared 4\n  set last {}\n  return err\nend\n')
            (folder/'body.vive').write_text(body.format(7))
            for flag,tag,payload in [('true','Good',[{'fst':1,'snd':2},0]),
                                     ('false','Bad',[{'fst':4,'snd':7}])]:
                out = self.invoke(folder, 'run', folder, '--surface', '--entry', 'sample.read', '--inputs', flag)
                self.assertEqual(out, dict(status='ok', value=dict(tag=tag, payload=payload)))
            (folder/'body.vive').write_text(body.format(42))
            self.assertIn('cannot establish err word', self.invoke(folder, 'check', folder, expected=1))

    def test_frozen_reports_selection_private_finalizers_and_Core_only_scope(self):
        request = json.loads((PACKET / 'HEADER.json').read_text())
        expected = json.loads((PACKET / 'EXPECTED.json').read_text())
        with workspace() as folder:
            self.assertEqual(self.projection(request, folder), expected)
            for row in expected['signatures']:
                selected = dict(request, entry=row['name'])
                self.assertEqual(self.projection(selected, folder), {'signatures': [row]})
            for entry, code in [('extrema.retire', 'S_VISIBILITY'),
                                ('extrema.missing', 'S_SIGNATURE'), ('maximum', 'S_SIGNATURE')]:
                with self.subTest(entry=entry):
                    self.assertIn(code, self.projection(dict(request, entry=entry), folder, 1))
            public_flag = copy.deepcopy(request)
            public_flag['logical']['scheme_library@1/extrema']['privateFinalizers'][0]['public'] = True
            self.assertEqual(self.projection(public_flag, folder), expected)
            self.assertIn('S_VISIBILITY', self.projection(dict(public_flag, entry='extrema.retire'), folder, 1))
            raw = copy.deepcopy(request)
            raw['logical']['scheme_library@1/extrema']['core']['raw'] = 'physical_sentinel'
            self.assertIn('S_UNSUPPORTED', self.projection(dict(raw, entry='extrema.raw'), folder, 1))

    def test_checked_effect_bounds_are_present_without_changing_pure_reports(self):
        request = json.loads((PACKET / 'HEADER_EFFECTS.json').read_text())
        expected = json.loads((PACKET / 'EXPECTED_EFFECTS.json').read_text())
        with workspace() as folder:
            self.assertEqual(self.projection(request, folder), expected)
            row = next(x for x in expected['signatures'] if x['name'] == 'extrema.choose')
            self.assertEqual(self.projection(dict(request, entry='extrema.choose'), folder),
                             {'signatures': [row]})

    def test_dotted_frame_suggests_a_call_through_the_default_import_alias(self):
        with workspace() as folder:
            manifest = folder / 'vive.toml'
            source = folder / 'lib.vive'
            manifest.write_text('[package]\nlanguage="1"\nname="tools"\nversion="1"\n'
                                '[[module]]\nname="bits.lanes"\nsurface=["lib.vive"]\n')
            source.write_text('module bits.lanes; pub fn advance(x:word) -> y:word { y = x + 1; }')
            entry = 'bits.lanes.advance'
            row, = self.invoke(folder, 'signature', folder, '--entry', entry)['signatures']
            archive = folder / 'tools.vpkg'
            self.invoke(folder, 'pack', folder, '--body', entry, '-o', archive)
            manifest.write_text('[package]\nlanguage="1"\nname="client"\nversion="1"\n'
                                '[dependencies]\ntools={artifact="tools.vpkg"}\n'
                                '[[module]]\nname="caller"\nsurface=["lib.vive"]\n')
            binding = next(call['text'] for call in row['calls'] if call['form'] == 'binding')
            source.write_text('module caller; import bits.lanes;\n'
                              f'pub fn one(x:word) -> y:word {{ {binding}; }}')
            self.assertEqual(self.invoke(folder, 'signature', archive, '--entry', entry)['signatures'], [row])
            self.assertEqual(self.invoke(folder, 'run', folder, '--entry', 'caller.one', '--inputs', '40')['result'], 41)

    def test_dotted_local_module_keeps_its_forwarded_grant_in_both_manifest_orders(self):
        with workspace() as folder:
            pkg = folder / 'pkg'
            pkg.mkdir()
            (pkg / 'owner.a.vive').write_text('module owner.a; pub id(x:Bool)->Bool !{spawn} { return x; }')
            (pkg / 'a.vive').write_text('module a; pub id(x:Bool)->Bool { return false; }')
            (pkg / 'client.vive').write_text('module client; import owner.a as q; pub pick = q.id();')
            for order in (('owner.a', 'a', 'client'), ('a', 'owner.a', 'client')):
                with self.subTest(order=order):
                    manifest = '[package]\nlanguage="1"\nname="owner"\nversion="1"\n'
                    for name in order:
                        manifest += f'[[module]]\nname="{name}"\nsurface=["{name}.vive"]\n'
                    (pkg / 'vive.toml').write_text(manifest)
                    row = self.invoke(folder, 'signature', pkg, '--entry', 'client.pick')['signatures'][0]
                    self.assertEqual(row['effects'], ['spawn'])
                    result = self.invoke(folder, 'run', pkg, '--entry', 'client.pick', '--inputs', '1')
                    self.assertEqual(result['result'], 1)

    def test_imported_template_paths_avoid_local_source_files(self):
        with workspace() as folder:
            dep = folder / 'dep'
            dep.mkdir()
            (dep / 'vive.toml').write_text('[package]\nlanguage="1"\nname="dep"\nversion="1"\n'
                                           '[[module]]\nname="extrema"\nsurface=["source.vive"]\n')
            (dep / 'source.vive').write_text('module extrema; pub maximum[T](a:T,b:T)->T {'
                                             ' if a<b {return b;} return a; }')
            paths = ['dep@1/extrema/maximum.vive', 'dep@1/extrema/maximum.import.vive']
            (folder / 'vive.toml').write_text('[package]\nlanguage="1"\nname="app"\nversion="1"\n[dependencies]\ndep="dep"\n'
                                               f'[[module]]\nname="client"\nsurface={json.dumps(paths)}\n')
            (folder / paths[0]).parent.mkdir(parents=True)
            (folder / paths[0]).write_text('module client; import dep.extrema as e; pub domain Byte=0..255; '
                                            'pub run(x:Byte,y:Byte)->Byte {return e.maximum(x,y);}')
            (folder / paths[1]).write_text('module client; pub local(x:Bool)->Bool {return x;}')
            result = self.invoke(folder, 'run', folder, '--entry', 'client.run', '--inputs', '3', '7')
            self.assertEqual(result['result'], 7)

    def test_file_private_body_shadows_public_physical_worker(self):
        with workspace() as folder:
            (folder / 'vive.toml').write_text('[package]\nlanguage="1"\nname="app"\nversion="1"\n'
                '[[module]]\nname="mixed"\nsurface=["source.vive"]\ncore=["physical.vive"]\n')
            (folder / 'physical.vive').write_text('proc h in input:word output?:word ok input output err input\n'
                                                  '  set output 13\n  return ok\nend\n')
            (folder / 'source.vive').write_text('module mixed; pub domain Word=0..18446744073709551615;\n'
                'h(input:Word)->Word {return input+1;}\n'
                'pub run(x:Word)->Word {return h(x);}\n'
                'pub via_core(x:Word)->Word {return mixed.h(x);}\n')
            for entry, expected in [('mixed.run', 4), ('mixed.via_core', 13)]:
                result = self.invoke(folder, 'run', folder, '--entry', entry, '--inputs', '3')
                self.assertEqual(result['result'], expected)

    def test_file_local_helper_and_dependency_member_have_distinct_symbols(self):
        with workspace() as folder:
            dep = folder / 'dep'
            dep.mkdir()
            (dep / 'vive.toml').write_text('[package]\nlanguage="1"\nname="app"\nversion="1/relay"\n'
                                         '[[module]]\nname="worker.vive"\nsurface=["external.vive"]\n')
            (dep / 'external.vive').write_text('module worker.vive; pub id(x:Bool)->Bool !{spawn} { return x; }')
            (folder / 'vive.toml').write_text('[package]\nlanguage="1"\nname="app"\nversion="1"\n[dependencies]\napp="dep"\n'
                                            '[[module]]\nname="relay"\nsurface=["worker.vive"]\n')
            (folder / 'worker.vive').write_text('module relay; import worker.vive as q; id(x:Bool)->Bool { return false; } '
                                               'pub nearby(x:Bool)->Bool { return id(x); } pub pick = q.id();')
            for name, value in [('nearby', 0), ('pick', 1)]:
                result = self.invoke(folder, 'run', folder, '--entry', f'relay.{name}', '--inputs', '1')
                self.assertEqual(result['result'], value)

    def test_repeated_forwarding_preserves_a_colliding_nominal_owner(self):
        with workspace() as folder:
            pkg = folder / 'pkg'
            pkg.mkdir()
            modules = {
                'a': 'pub domain N = 0..7; pub id(x:N)->N !{spawn} { return x; }',
                'owner.a': 'pub domain N = 0..1;',
                'relay': 'import a as q; pub pick = q.id();',
                'next': 'import relay as q; pub again = q.pick();',
            }
            manifest = '[package]\nlanguage="1"\nname="owner"\nversion="1"\n'
            for name, source in modules.items():
                manifest += f'[[module]]\nname="{name}"\nsurface=["{name}.vive"]\n'
                (pkg / f'{name}.vive').write_text(f'module {name}; {source}')
            (pkg / 'vive.toml').write_text(manifest)
            rows = {r['name']: r for r in self.invoke(folder, 'signature', pkg)['signatures']}
            self.assertEqual(rows['relay.pick']['parameters'], rows['next.again']['parameters'])
            self.assertEqual(rows['relay.pick']['success'], rows['next.again']['success'])
            run = self.invoke(folder, 'run', pkg, '--entry', 'next.again', '--inputs', '5')
            self.assertEqual(run['result'], 5)

    def test_forwarded_builtin_views_survive_local_nominal_names(self):
        with workspace() as folder:
            pkg = folder / 'pkg'
            pkg.mkdir()
            names = ('lib', 'relay', 'next')
            (pkg / 'vive.toml').write_text('[package]\nlanguage="1"\nname="types"\nversion="1"\n' + ''.join(
                f'[[module]]\nname="{n}"\nsurface=["{n}.vive"]\n' for n in names))
            (pkg / 'lib.vive').write_text('module lib; pub use(view b:Bytes,view w:Words)->Bool { return true; }')
            (pkg / 'relay.vive').write_text('module relay; import lib as q; pub domain Bytes=0..7; '
                                           'pub domain Words=0..7; pub pick = q.use();')
            (pkg / 'next.vive').write_text('module next; import relay as q; pub again = q.pick();')
            rows = {r['name']: r for r in self.invoke(folder, 'signature', pkg)['signatures']}
            self.assertEqual(rows['lib.use']['parameters'], rows['next.again']['parameters'])

    def test_import_alias_selects_its_owner_when_named_after_the_calling_module(self):
        with workspace() as folder:
            pkg = folder / 'pkg'
            pkg.mkdir()
            (pkg / 'vive.toml').write_text(
                '[package]\nlanguage="1"\nname="same"\nversion="1"\n'
                '[[module]]\nname="lib"\nsurface=["lib.vive"]\n'
                '[[module]]\nname="relay"\nsurface=["relay.vive"]\n')
            (pkg / 'lib.vive').write_text('module lib; pub id(x:Bool)->Bool !{spawn} { return x; }')
            relay = pkg / 'relay.vive'
            body = ('module relay; import lib as relay; pub id(x:Bool)->Bool { return false; } '
                    'pub pick = relay.id();')
            relay.write_text(body)
            result = self.invoke(folder, 'run', pkg, '--entry', 'relay.pick', '--inputs', '1')
            self.assertEqual(result['result'], 1)
            relay.write_text(body + ' pub caller(x:Bool)->Bool { return pick(x); }')
            self.assertIn('S_EFFECT', self.invoke(folder, 'check', pkg, expected=1))

    def test_shared_prototype_checks_the_body_without_rebinding_its_inputs(self):
        with workspace() as folder:
            pkg = folder / 'pkg'
            pkg.mkdir()
            (pkg / 'api.vive').write_text('module lib; pub domain N = 0..7; pub domain Other = 0..7; '
                                          'pub leaf(first:N,last:N)->N;')
            (pkg / 'impl.vive').write_text('module lib; implements leaf(last,first) { return last; }')
            proto = pkg / 'proto.vive'
            for files in (['impl.vive', 'proto.vive'], ['proto.vive', 'impl.vive']):
                with self.subTest(files=files):
                    (pkg / 'vive.toml').write_text(
                        '[package]\nlanguage="1"\nname="prototypes"\nversion="1"\n'
                        f'[[module]]\nname="lib"\ninterface="api.vive"\nsurface={json.dumps(files)}\n')
                    proto.write_text('module lib; leaf(first:N,last:N)->N;')
                    run = self.invoke(folder, 'run', pkg, '--entry', 'lib.leaf', '--inputs', '3', '5')
                    self.assertEqual(run['result'], 3)
                    proto.write_text('module lib; leaf(first:N,last:Other)->N;')
                    self.assertIn('S_SIGNATURE', self.invoke(folder, 'check', pkg, expected=1))

    def test_shared_grant_survives_a_separately_typed_implementation(self):
        with workspace() as folder:
            pkg = folder / 'pkg'
            pkg.mkdir()
            (pkg / 'vive.toml').write_text(
                '[package]\nlanguage="1"\nname="shared"\nversion="1"\n'
                '[[module]]\nname="lib"\ninterface="api.vive"\nsurface=["impl.vive"]\n')
            api, impl = pkg / 'api.vive', pkg / 'impl.vive'
            head = 'module lib; pub domain N = 0..7; pub leaf(x:N)->N'
            api.write_text(head + ' !{spawn};')
            relay = 'pub relay(x:N)->N { return leaf(x); }'
            for bound in ('', '!{}'):
                with self.subTest(bound=bound):
                    impl.write_text(f'module lib; leaf(x:N)->N {bound} {{ return x; }} ' + relay)
                    self.assertIn('S_EFFECT', self.invoke(folder, 'check', pkg, expected=1))

            impl.write_text('module lib; leaf(x:N)->N !{} { return x; }')
            row = self.invoke(folder, 'signature', pkg, '--entry', 'lib.leaf')['signatures'][0]
            self.assertEqual(row['effects'], ['spawn'])
            transitive = ('module lib; leaf(x:N)->N !{} { return helper(x); } '
                          'helper(x:N)->N !{spawn} { return x; }')
            impl.write_text(transitive)
            self.assertIn('S_EFFECT', self.invoke(folder, 'check', pkg, expected=1))
            impl.write_text(transitive.replace(' !{}', ''))
            self.invoke(folder, 'check', pkg)

            api.write_text(head + ';')
            impl.write_text('module lib; leaf(x:N)->N !{spawn} { return x; }')
            self.assertIn('S_EFFECT', self.invoke(folder, 'check', pkg, expected=1))

    def test_alias_chain_inherits_the_nearest_shared_grant(self):
        with workspace() as folder:
            pkg = folder / 'pkg'
            pkg.mkdir()
            (pkg / 'vive.toml').write_text(
                '[package]\nlanguage="1"\nname="shared"\nversion="1"\n'
                '[[module]]\nname="client"\nsurface=["client.vive"]\n'
                '[[module]]\nname="relay"\ninterface="api.vive"\nsurface=["impl.vive"]\n'
                '[[module]]\nname="lib"\nsurface=["lib.vive"]\n')
            client, api, lib = pkg / 'client.vive', pkg / 'api.vive', pkg / 'lib.vive'
            contract = 'module relay; pub leaf(x:Bool)->Bool'
            target = 'module lib; pub id(x:Bool)->Bool'
            alias = 'module client; import relay as r; pub pick = r.leaf();'
            (pkg / 'impl.vive').write_text('module relay; import lib as q; leaf = q.id();')
            api.write_text(contract + ' !{spawn};')
            lib.write_text(target + ' { return x; }')
            client.write_text(alias + ' pub caller(x:Bool)->Bool { return pick(x); }')
            self.assertIn('S_EFFECT', self.invoke(folder, 'check', pkg, expected=1))

            client.write_text(alias)
            row = self.invoke(folder, 'signature', pkg, '--entry', 'client.pick')['signatures'][0]
            self.assertEqual(row['effects'], ['spawn'])
            api.write_text(contract + ';')
            lib.write_text(target + ' !{spawn} { return x; }')
            self.assertIn('S_EFFECT', self.invoke(folder, 'check', pkg, expected=1))

    def test_named_forwarding_uses_the_shared_parameter_positions(self):
        with workspace() as folder:
            pkg = folder / 'pkg'
            pkg.mkdir()
            (pkg / 'vive.toml').write_text(
                '[package]\nlanguage="1"\nname="labels"\nversion="1"\n'
                '[[module]]\nname="lib"\ninterface="api.vive"\nsurface=["impl.vive"]\n'
                '[[module]]\nname="client"\nsurface=["client.vive"]\n')
            (pkg / 'api.vive').write_text('module lib; pub domain N = 0..7; pub leaf(first:N,last:N)->N;')
            (pkg / 'impl.vive').write_text('module lib; implements leaf(last,first) { return last; }')
            (pkg / 'client.vive').write_text('module client; import lib as q; pub fixed = q.leaf(first:3);')
            result = self.invoke(folder, 'run', pkg, '--entry', 'client.fixed', '--inputs', '5')
            self.assertEqual(result['result'], 3)

    def test_imported_signatures_keep_their_types_when_the_consumer_shadows_a_module(self):
        with workspace() as folder:
            owner, app = folder / 'owner', folder / 'app'
            owner.mkdir()
            app.mkdir()
            (owner / 'vive.toml').write_text('[package]\nlanguage="1"\nname="owner"\nversion="1"\n'
                '[[module]]\nname="source"\nsurface=["source.vive"]\n'
                '[[module]]\nname="relay"\nsurface=["relay.vive"]\n')
            (owner / 'source.vive').write_text('module source; pub domain N=0..7; pub id(x:N)->N {return x;}')
            (owner / 'relay.vive').write_text('module relay; import source as other; '
                'pub id(x:other.N)->other.N {return x;} pub pick = other.id();')
            self.invoke(folder, 'pack', owner, '-o', folder / 'owner.vpkg',
                        '--body', 'source.id', '--body', 'relay.pick')
            # Both modules export id. An incomplete request must leave the first archive usable.
            self.invoke(folder, 'pack', owner, '-o', folder / 'owner.vpkg', '--body', 'id', expected=1)
            for member, local, original, dep in (
                ('id', 'source', 'owner.source', 'path="../owner"'),
                ('pick', 'owner.source', 'source', 'artifact="../owner.vpkg"'),
            ):
                with self.subTest(member=member, local=local):
                    (app / 'vive.toml').write_text('[package]\nlanguage="1"\nname="app"\nversion="1"\n'
                        f'[[module]]\nname="{local}"\nsurface=["client.vive"]\n[dependencies]\nowner={{{dep}}}\n')
                    header = f'module {local}; import {original} as original; import relay as r; pub domain N=0..7;'
                    body = f'{{ return r.{member}(x); }}'
                    client = app / 'client.vive'
                    client.write_text(f'{header} pub go(x:original.N)->original.N {body}')
                    run = self.invoke(folder, 'run', app, '--entry', local + '.go', '--inputs', '5')
                    self.assertEqual(run['result'], 5)
                    client.write_text(f'{header} pub go(x:N)->N {body}')
                    self.assertIn('S_TYPE', self.invoke(folder, 'check', app, expected=1))

    def test_paired_implementation_supplies_the_declared_nominal_contract(self):
        with workspace() as folder:
            pkg = folder / 'pkg'
            pkg.mkdir()
            (pkg / 'vive.toml').write_text(
                '[package]\nlanguage="1"\nname="shared"\nversion="1"\n'
                '[[module]]\nname="lib"\ninterface="api.vive"\nsurface=["impl.vive"]\n'
                '[[module]]\nname="other"\nsurface=["other.vive"]\n')
            (pkg / 'other.vive').write_text('module other; pub id(x:Bool)->Bool { return x; }')
            prefix = 'module lib; pub domain N = 0..7; pub domain Other = 0..7; pub leaf'
            cases = [
                ('(x:N)->N', 'leaf(x:Other)->N { return 3; }'),
                ('(x:N)->N', 'leaf(x:N)->Other { return 3; }'),
                ('(x:Bool)->Bool', 'import other as q; leaf = q.id(x:true);'),
                ('(view x:Bytes)->Bool', 'leaf(edit x:Bytes)->Bool { x[0] = 1; return true; }'),
            ]
            for header, implementation in cases:
                with self.subTest(header=header, implementation=implementation):
                    (pkg / 'api.vive').write_text(prefix + header + ';')
                    (pkg / 'impl.vive').write_text('module lib; ' + implementation)
                    self.assertIn('S_SIGNATURE', self.invoke(folder, 'check', pkg, expected=1))

            (pkg / 'api.vive').write_text(prefix + '(x:N,x:N)->N;')
            (pkg / 'impl.vive').write_text('module lib; implements leaf(a,b) { return a; }')
            self.assertIn('S_DUPLICATE', self.invoke(folder, 'check', pkg, expected=1))

    def test_Source_reports_declared_and_private_inferred_requirements(self):
        cases = json.loads((PACKET / 'EFFECT_CASES.json').read_text())['source']
        original = (PACKET / cases['file']).read_text()
        with workspace() as folder:
            path = folder / 'effects.vive'
            path.write_text(original)
            result = subprocess.run([ROOT / 'surface/vive', 'signature', path],
                capture_output=True, text=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            signatures = {x['name']: x for x in json.loads(result.stdout)['signatures']}
            context = subprocess.run([ROOT / 'surface/vive', 'context', path, '--entry', 'run',
                                      '--expand', 'leaf', '--expand', 'pure', '--expand', 'empty'],
                                     capture_output=True, text=True, timeout=60)
            self.assertEqual(context.returncode, 0, context.stderr)
            for rows in (signatures, json.loads(context.stdout)['functions']):
                for name, expected in cases['rows'].items():
                    if 'effects' in expected:
                        self.assertEqual(rows[name]['effects'], expected['effects'])
                    else:
                        self.assertNotIn('effects', rows[name])
            for name in ('pure', 'empty'):
                api = subprocess.run([ROOT / 'surface/vive', 'api', path, '--entry', name],
                    capture_output=True, text=True, timeout=60)
                self.assertEqual(api.returncode, 0, api.stdout + api.stderr)
                fn = json.loads(api.stdout)['functions'][name]
                if name == 'pure': self.assertNotIn('effects', fn)
                else: self.assertEqual(fn['effects'], [])
            path.write_text(original.replace('pub run(x:N)->N !{spawn}', 'pub run(x:N)->N', 1))
            refused = subprocess.run([ROOT / 'surface/vive', 'signature', path],
                capture_output=True, text=True, timeout=60)
            self.assertEqual(refused.returncode, 2, refused.stdout + refused.stderr)
            self.assertIn('S_EFFECT', refused.stdout + refused.stderr)
            self.assertNotIn('"signatures"', refused.stdout)

    def test_required_definitions_are_validated_before_selecting_an_ordinary_row(self):
        original = json.loads((PACKET / 'HEADER.json').read_text())
        with workspace() as folder:
            for mutation in ('origin', 'name', 'source', 'missing', 'key'):
                with self.subTest(mutation=mutation):
                    request = copy.deepcopy(original)
                    request['entry'] = 'extrema.choose'
                    module = request['logical']['scheme_library@1/extrema']
                    row = module['sourceSchemes'][0]
                    if mutation == 'origin': row['origin'] = 'other@1/extrema'
                    elif mutation == 'name': row['name'] = 'renamed'
                    elif mutation == 'source':
                        row['source'] = 'module extrema; pub maximum[T](a:T,b:T)->T { return missing; }'
                    elif mutation == 'missing': del row['source']
                    else: request['logical'] = {'other@1/extrema': module}
                    self.projection(request, folder, 1)

    def test_source_and_root_artifact_queries_match_after_source_removal(self):
        expected = json.loads((PACKET / 'EXPECTED.json').read_text())
        # The full image also retains the header of the concrete implementation.
        expected['signatures'][0]['declaration'] = {'file': 'scheme_library@1/source.vive', 'line': 7, 'column': 5}
        with workspace() as folder:
            library = folder / 'library'
            library.mkdir()
            source = library / 'source.vive'
            original = (PACKET / 'source.vive').read_text()
            source.write_text(original)
            (library / 'vive.toml').write_text('[package]\nlanguage="1"\nname="scheme_library"\nversion="1"\n'
                '[[module]]\nname="extrema"\nsurface=["source.vive"]\n')
            self.assertEqual(self.invoke(folder, 'signature', library), expected)
            for row in expected['signatures']:
                self.assertEqual(self.invoke(folder, 'signature', library, '--entry', row['name']),
                                 {'signatures': [row]})
            archive = folder / 'library.vpkg'
            self.invoke(folder, 'pack', library, '--no-summaries', '-o', archive)
            source.unlink()
            self.assertEqual(self.invoke(folder, 'signature', archive), expected)
            self.assertIn('S_SIGNATURE', self.invoke(folder, 'signature', archive,
                '--entry', 'extrema.missing', expected=1))
            # A new body is checked through the same source and artifact cache paths.
            source.write_text(original.replace('if a < b', 'if a > b', 1))
            self.invoke(folder, 'pack', library, '--no-summaries', '-o', archive)
            source.unlink()
            self.assertEqual(self.invoke(folder, 'signature', archive), expected)
            # A changed declared bound must change the compact header on the same cache.
            changed = original.replace('pub choose(a:Count,b:Count)->Count {',
                'pub choose(a:Count,b:Count)->Count !{spawn} {', 1)
            self.assertNotEqual(changed, original)
            source.write_text(changed)
            self.invoke(folder, 'pack', library, '--no-summaries', '-o', archive)
            source.unlink()
            with_effect = copy.deepcopy(expected)
            with_effect['signatures'][0]['effects'] = ['spawn']
            self.assertEqual(self.invoke(folder, 'signature', archive), with_effect)
            source.write_text(original)
            self.invoke(folder, 'pack', library, '--no-summaries', '-o', archive)
            shutil.rmtree(library)
            self.assertEqual(self.invoke(folder, 'signature', archive), expected)
            original_archive = archive.read_bytes()
            with ZipFile(archive) as saved:
                members = {name: saved.read(name) for name in saved.namelist()}
            image = json.loads(members['interface.json'])
            image['logical']['scheme_library@1/extrema']['sourceSchemes'][0]['source'] = (
                'module extrema; pub maximum[T](a:T,b:T)->T { return missing; }')
            members['interface.json'] = json.dumps(image).encode()
            with ZipFile(archive, 'w', compression=ZIP_DEFLATED) as altered:
                for name, payload in members.items(): altered.writestr(name, payload)
            self.assertIn('missing', self.invoke(folder, 'signature', archive,
                '--entry', 'extrema.choose', expected=1))
            archive.write_bytes(original_archive)
            self.assertEqual(self.invoke(folder, 'signature', archive), expected)


if __name__ == '__main__':
    unittest.main()
