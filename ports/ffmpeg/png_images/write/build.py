"""Compile the PNG/APNG header, resource and frame-choice workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1]/'core'
HEADERS = ('png_writer_start', 'png_writer_end_image', 'png_writer_header', 'png_writer_payload',
           'png_writer_icc_name','png_writer_colors','png_writer_light','png_writer_primaries','png_writer_mastering',
           'png_writer_gamma','png_writer_significant','png_writer_palette')
PLAN = ('png_writer_initialize','png_writer_packet_size','png_writer_metadata_size',
        'png_writer_palette_sequence','png_writer_candidate','png_writer_clear',
        'png_writer_animation_step','png_writer_trial_result','png_writer_retain')
ROOTS = HEADERS + PLAN + ('png_writer_chunk',)

def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for file, target in [('writer.h','vive_png_writer.h'),('metadata.inc','vive_png_writer.inc')]:
        copyfile(HERE/file, out/target)
    return archive_exports(out, native, runtime, cc, 'vive_png_writer.h', 'libvive_png_writer.a',
        [(HERE/'headers.vive',HEADERS,(CORE/'std/ambient_f64.vive',)),(HERE/'plan.vive',PLAN,()),
         (PORT/'png_encode.vive',('png_writer_chunk',),())],
        procedures={'png_writer_chunk':'png_encode_chunk'}, value_roots=tuple(n for n in ROOTS if n!='png_writer_clear'))
