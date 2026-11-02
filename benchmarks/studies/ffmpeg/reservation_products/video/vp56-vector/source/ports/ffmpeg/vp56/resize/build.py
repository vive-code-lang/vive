"""Build the checked VP5/VP6 picture workspace and frame descriptor provider."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent
GRID = ('vp56_macroblock_extent', 'vp56_resize')
FRAMES = ('vp56_frames_acquire', 'vp56_frames_release')
PICTURES = ('vp56_reference_ready', 'vp56_stage_reference', 'vp56_publish_pictures')
INTAKE = ('vp56_prepare_picture',)
MODELS = ('vp56_prepare_models',)
PROBABILITIES = ('vp56_mb_type_probabilities',)
PREDICTORS = ('vp56_vector_predictors',)
ROOTS = GRID + FRAMES + PICTURES + INTAKE + MODELS + PROBABILITIES + PREDICTORS


def library(out, compiler, cc, runtime, *, local=False, sanitize=False):
    include = out / 'include'
    include.mkdir(parents=True, exist_ok=True)
    for name in ('vive_vp56_resize.h', 'vp56_resize_root.h'):
        shutil.copyfile(HERE / name, include / name)
    grid = HERE / 'grid.vive'
    frames = HERE / 'descriptors.vive'
    pictures = HERE / 'pictures.vive'
    intake = HERE / 'intake.vive'
    models = HERE / 'models.vive'
    probabilities = HERE / 'probabilities.vive'
    predictors = HERE / 'predictors.vive'
    groups = [(grid, GRID, (grid,)), (frames, FRAMES, (frames,)),
              (pictures, PICTURES, (pictures,)), (intake, INTAKE, (intake,)),
              (models, MODELS, (models,)), (probabilities, PROBABILITIES, (probabilities,)),
              (predictors, PREDICTORS, (predictors,))]
    flags = ('-fsanitize=address,undefined', '-fno-sanitize-recover=all',
             '-fno-omit-frame-pointer') if sanitize else ()
    archive = archive_exports(out, compiler, runtime, cc, 'include/vive_vp56_resize.h',
                             'libvive_vp56resize.a', groups, flags)
    if local:
        embed_exports(include / 'vp56_resize_root.h', compiler, runtime,
                      'VIVE_VP56_RESIZE_LOCAL', 'vive_vp56_resize.h', groups)
    return archive
