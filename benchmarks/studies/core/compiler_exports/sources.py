"""Materialize the original Core sources, including the frozen mixed-revision service graph."""
from dataclasses import dataclass
from functools import lru_cache
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
INPUTS = HERE / 'inputs'


@dataclass(frozen=True)
class Request:
    name: str
    source: str
    procedure: str
    pin: str
    symbol: str = ''
    trusted: tuple = ()
    many: tuple = ()
    status: int = 0
    local: tuple = ()


def requests(study):
    if study == 'clang-copies':
        return [Request('utf8', 'ports/defradb/bootstrap_typed_fields/utf8.vive', 'valid_utf8', '1cc730a0a', 'vive_fuel'),
                Request('wide-genesis', 'ports/defradb/natural_blockstore/wide.vive', 'store_wide_genesis', 'wide-source', 'vive_fuel')]
    if study == 'ordinary-bindings':
        wide = 'core/bench/slice-bound-sort/cached_wide.vive'
        return [Request('existing-policy', 'core/bench/static-methods/order.vive', 'scan_ascending', '10305f0e', 'vive_scan'),
                Request('existing-worker', 'core/bench/static-methods/effects.vive', 'worker_sum', '10305f0e', 'vive_worker_sum'),
                Request('wide-explicit', wide, 'wide_rows', 'f33494d43', 'vive_wide_rows', (wide,)),
                Request('wide-ordinary', wide, 'wide_rows', '6c7fa903b', 'vive_wide_rows', (wide,))]
    if study == 'contextual-calls':
        rows = [Request('calls-' + str(n), f'calls-{n}.vive', 'many', 'fixture', many=('many',)) for n in (2, 32, 256, 1024)]
        for name, path, proc, pin in (
            ('encode', 'ports/ffmpeg/wavpack/encoder/residual.vive', 'wv_encode_words', '8cd34f00'),
            ('decode', 'ports/ffmpeg/wavpack/decoder/unpack.vive', 'wv_pcm_unpack', '8cd34f00'),
            ('predict', 'ports/ffmpeg/wavpack/decoder/predictor.vive', 'wv_predict', '8cd34f00'),
            ('defra-edges', 'ports/defradb/dag_history/edges.vive', 'dependency_offsets', '2b90fe84'),
            ('defra-sha', 'ports/defradb/block_sha256/digest.vive', 'block_sha256', '2b90fe84'),
            ('search', 'core/bench/algorithms/search.vive', 'search_run', '2b90fe84')):
            rows.append(Request(name, path, proc, pin, trusted=(path,) if name.startswith('defra-') else (), many=(proc,)))
        return rows
    if study == 'label-conditions':
        roots = [('fields', 'core/bench/optimizer/fixed-byte-bounds/fields.vive', 'fields'),
                 ('plain', 'core/bench/optimizer/loop-version/owned-prefix.vive', 'transform_frame'),
                 ('cid', 'ports/defradb/block_sha256/digest.vive', 'block_sha256'),
                 ('uuid', 'ports/defradb/docid_v5/uuid.vive', 'docid_v5'),
                 ('md5', 'core/std/md5.vive', 'md5_update')]
        rows = [Request(n, p, proc, '4bd7e8de', 'vive_' + n) for n, p, proc in roots]
        names = ('mkv_open', 'mkv_select', 'mkv_track', 'mkv_packet', 'mkv_laces', 'mkv_m4v_copy', 'mkv_data_copy',
                 'mkv_head_need', 'mkv_open_prefix', 'mkv_block', 'mkv_pick', 'mkv_stream_plan', 'mkv_stream_time',
                 'mkv_stream_end', 'mkv_m4v_views', 'mkv_data_views', 'mkv_track_delay', 'mkv_track_timing',
                 'opus_packet', 'mkv_laced_frames', 'mkv_packet_detail', 'mkv_block_detail', 'mkv_lace_trim')
        return rows + [Request('matroska', 'ports/ffmpeg/matroska/stream.vive', 'mkv_open', '4bd7e8de', many=names)]
    if study == 'resource-equations':
        rows = [Request('node-' + n, f'node-{n}.vive', 'run', 'fixture', 'vive_cost', status=int(n == 'ticket'))
                for n in ('word', 'settle', 'ticket')]
        return rows + [Request(n, p, proc, '22f14aaa', 'vive_cost') for n, p, proc in (
            ('vector', 'core/bench/resource/containers.vive', 'vector_case'),
            ('cursor', 'ports/defradb/native_query/borrowed.vive', 'backward_next'),
            ('png', 'ports/ffmpeg/png.vive', 'png_unfilter'))]
    if study == 'reference-memory':
        return [Request('stack', 'core/bench/resource/fault-stack/stack.vive', 'fault_stack', '1cf238635'),
                Request('escaping', 'core/bench/resource/escaping-choice/client.vive', 'escape_two', '1cf238635',
                        trusted=('core/bench/resource/escaping-choice/handles.vive',)),
                Request('defra', 'ports/defradb/bootstrap_typed_client/session.vive', 'session', '1cf238635', 'vive_typed_session',
                        ('ports/defradb/bootstrap_typed_client/stdio.vive',)),
                Request('mpeg4', 'ports/ffmpeg/encode/driver.vive', 'encode_mpeg4', '1cf238635',
                        trusted=('ports/ffmpeg/encode/codec.vive',)),
                Request('g711', 'ports/ffmpeg/g711.vive', 'encode_mulaw', '1cf238635')]
    if study in ('foreign-parameters', 'foreign-slots'):
        view = 'core/bench/foreign/readonly-view/views.vive'
        roots = ('direct', 'window', 'nested', 'reborrow', 'overlapping', 'reported')
        service = 'ports/defradb/bootstrap_typed_client/'
        pin = '49819a41a' if study == 'foreign-parameters' else 'f6b89aea9'
        return [Request('read', view, '', pin, trusted=(view,), local=roots),
                Request('service', service + 'session.vive', 'session', pin, 'vive_typed_session',
                        trusted=(service + 'stdio.vive',))]
    if study == 'worker-functions':
        return [Request('encode', 'ports/ffmpeg/wavpack/encoder/residual.vive', 'wv_encode_words',
                        '0e829a508', many=('wv_encode_words',))]
    if study == 'foreign-worker':
        wav = 'ports/ffmpeg/wavpack/format/input.vive'
        html = 'ports/ffmpeg/html_subtitles/convert.vive'
        return [Request('wv-open', wav, 'wv_file_open', 'foreign-source', trusted=(wav,)),
                Request('html', html, 'html_convert', 'foreign-source', trusted=(html, 'ports/ffmpeg/html_subtitles/font.vive')),
                Request('wv-block', 'ports/ffmpeg/wavpack/format/header.vive', 'wv_file_block', 'foreign-source')]
    raise KeyError(study)


def issuer_revision(core):
    receipt = core.parent / 'revision'
    if receipt.is_file():
        return receipt.read_text().strip()
    return subprocess.check_output(['git', '-C', core, 'rev-parse', 'HEAD'], text=True).strip()


@lru_cache(maxsize=None)
def git_source(repo, pin, path):
    return subprocess.check_output(['git', '-C', repo, 'show', f'{pin}:{path}'], text=True)


def materialize(repo, dest, request, legacy):
    def content(rel):
        if request.pin == 'fixture':
            if rel.startswith('calls-'):
                count = int(Path(rel).stem.split('-')[1]); source = (INPUTS / 'calls-2.vive').read_text()
                first = '  call bump 1 acc ?\n  call bump 2 acc ?\n'
                return source.replace(first, first * (count // 2))
            return (INPUTS / rel).read_text()
        if request.pin.endswith('-source'):
            mapping = json.loads((INPUTS / (request.pin + '.json')).read_text())
            if mapping[rel]:
                return git_source(repo, mapping[rel], rel)
            held = 'held' if request.pin == 'wide-source' else 'foreign-held'
            return (INPUTS / held / rel).read_text()
        return git_source(repo, request.pin, rel)

    def visit(rel):
        path = dest / rel
        if path.exists():
            return path
        data = content(rel)
        imports = re.findall(r'^import\s+(\S+)\s*$', data, re.M)
        if not legacy:
            data = re.sub(r'^import storage\s*\n', '', data, flags=re.M)
        elif rel == request.source and request.name != 'plain' and 'storage' not in imports:
            data = 'import storage\n' + data
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data)
        for module in imports:
            if module.endswith('.vive'):
                visit(os.path.normpath(str(Path(rel).parent / module)))
        return path

    for rel in request.trusted:
        visit(rel)
    return visit(request.source)
