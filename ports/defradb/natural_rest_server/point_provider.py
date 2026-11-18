"""Build the point planner and its GraphQL workers for the server and probes."""
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
MODULES = HERE.parent / 'natural_graphql_point'
sys.path.insert(0, str(HERE.parents[2] / 'core/tools'))
from native_artifacts import export_local, export_many, publish_header
from native_build_inputs import locked
from native_objects import assemble_archive, compile_object, link_executable


def build(core: Path, out: Path, *, probe: Path | None = None) -> Path:
    native = core / '.lake/build/bin/nativeC'
    cc = os.environ.get('CC', 'clang')
    flags = ['-std=c11', '-O2', '-I', out, '-I', core / 'runtime', '-I', HERE]
    archive = out / 'libvive_point.a'
    with locked(archive):
        public = ('--public-prefix', 'vive_')
        host = ('--c-host', HERE / 'point_plan.members')
        export_local(native, [MODULES / 'plan_wire.vive', *public,
                              '--from', MODULES / 'plan_fields.vive', *public, *host,
                              '--from', MODULES / 'plan.vive', *public, *host], out / 'plan.inc')
        groups = {
            'request': ('natural_graphql_point_request', 'vive_graphql_point_request'),
            'point': ('--public-prefix', 'vive_graphql_'),
            'errors': public,
            'row_window': ('point_window_list', 'vive_point_window_list'),
        }
        sources = [HERE / 'point_plan.c']
        symbols = []
        for module, args in groups.items():
            interface = export_many(native, MODULES / f'{module}.vive', out, args)
            for entry in interface['exports']:
                symbols.append(entry['symbol'])
                sources.extend(out / name for name in entry['files'] if name.endswith('.c'))
        publish_header(out, 'point_exports.h', symbols)

        objects = []
        for source in sources:
            obj = out / (source.stem + '.o')
            compile_object(source, obj, cc, flags)
            objects.append(obj)
        assemble_archive(archive, objects)
        if probe is None:
            return archive
        obj = out / 'probe.o'
        program = out / 'point-probe'
        compile_object(probe, obj, cc, flags)
        link_executable(program, [obj, archive], cc)
        return program


if __name__ == '__main__':
    build(Path(sys.argv[1]), Path(sys.argv[2]))
