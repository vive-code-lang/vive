"""Build the public AVFrame graph and copy-backend workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROWS = ("sws_graph_transfer", "sws_graph_clear")
PLANE_FILL = ("sws_graph_fill_plane",)
COPY_SPAN = ("sws_graph_copy_span",)
PUBLIC = ("sws_graph_share", "sws_graph_scale_frame", "sws_graph_prepare_frame")
PLAN = ("sws_graph_plan", "sws_graph_plane_program")
LANES = ("sws_graph_uint_lane",)
LAYOUT = ("sws_graph_fraction", "sws_graph_uint_cast", "sws_graph_field")
FLOAT = ("sws_graph_float_lane", "sws_graph_float_cast", "sws_graph_dither", "sws_graph_affine",
         "sws_graph_dither_table", "sws_graph_linear_table")
SELECTION = ("sws_graph_match", "sws_graph_compile_tables", "sws_graph_append", "sws_graph_free_chain")
CONSTANTS = ("sws_graph_constants",)
CHAIN = SELECTION + CONSTANTS
SHUFFLE = ("sws_graph_shuffle",)
METADATA = ("sws_graph_identity", "sws_graph_widest", "sws_graph_matrix_mask")
RANGES = ("sws_graph_apply",)
ANALYSIS = ("sws_graph_analyze", "sws_graph_forward", "sws_graph_backward")
RULES = ("sws_graph_optimize", "sws_graph_scalar_rule", "sws_graph_read_rule", "sws_graph_swizzle_rule",
         "sws_graph_clear_rule", "sws_graph_clamp_rule", "sws_graph_dither_rule")
COMMUTE = ("sws_graph_move_clear", "sws_graph_move_swizzle", "sws_graph_move_scale")
MATRIX = ("sws_graph_linear_rule",)
DISPATCH = ("sws_graph_rwshape", "sws_graph_setup", "sws_graph_dispatch", "sws_graph_tail_block")
SCHEDULE = ("sws_graph_plane_slice", "sws_graph_slice", "sws_graph_chroma", "sws_graph_frame_field", "sws_graph_render")

COMPILE = ("sws_graph_convert",)
CONSTRUCTION = ("sws_graph_initialize",)
LIFETIME = ("sws_graph_create", "sws_graph_release", "sws_graph_cached", "sws_graph_equal_options")
BUFFERS = ("sws_graph_planes", "sws_graph_output", "sws_graph_add")
LEGACY = ('sws_graph_legacy', 'sws_graph_legacy_subpass')
STORAGE = ("sws_graph_duplicate", "sws_graph_remove", "sws_graph_insert", "sws_graph_free_list")
DIAGNOSTICS = ("sws_graph_diagnostics", "sws_graph_diagnostic_op")
BACKENDS = ("sws_graph_backend", "sws_graph_backends", "sws_graph_compile_pass")
PORTABLE = ("sws_graph_portable", "sws_graph_blocks")
VECTORS = ("sws_graph_shuffle_geometry", "sws_graph_shuffle_pixels", "sws_graph_reverse_lanes",
           "sws_graph_vector_clear", "sws_graph_repeat_clear", "sws_graph_vector_dither", "sws_graph_vector_plan")
VECTOR_FLOAT = ("sws_graph_f32_table",)
VECTOR_EXECUTE = ("sws_graph_vector_execute", "sws_graph_vector_input", "sws_graph_vector_output",
                  "sws_graph_vector_operation")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_swscale_graph.h", "graph_planes.h", "graph_memcpy.h", "graph_lanes.h", "graph_chain.h",
                 "graph_ops.h", "graph_view.h", "graph_rewrite.h", "graph_dispatch.h", "graph_schedule.h",
                 "graph_compile.h", "graph_construction.h", "graph_lifetime.h", "graph_buffers.h", "graph_legacy.h",
                 "graph_storage.h", "graph_backends.h", "graph_portable.h", "graph_compile_pass.h",
                 "graph_vector.h", "graph_vector_driver.h", "graph_copy.h", "graph_vector_execute.h", "graph_portable_rows.h", "graph_public.h", "graph_diagnostics.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "avframe_span.h", out / "swscale_avframe_span.h")
    copyfile(HERE.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    plan = HERE / "plan.vive"
    fp = HERE / "float.vive"
    selection = HERE / "selection.vive"
    ops = HERE / "ops.vive"
    components = HERE / "components.vive"
    rewrite = HERE / "rewrite.vive"
    dispatch = HERE / "dispatch.vive"
    schedule = HERE / "schedule.vive"
    compile_ops = HERE / "compile.vive"
    construction = HERE / "construction.vive"
    lifetime = HERE / "lifetime.vive"
    buffers = HERE / "buffers.vive"
    legacy = HERE / "legacy.vive"
    storage = HERE / "storage.vive"
    backends = HERE / "backends.vive"
    vector = HERE / "vectors.vive"
    executor = HERE / "vector_execute.vive"
    public = HERE / "public.vive"
    diagnostics = HERE / "diagnostics.vive"
    return archive_exports(out, native, runtime, cc, "vive_swscale_graph.h", "libvive_swscale_graph.a",
                           [(HERE / "rows.vive", ROWS + PLANE_FILL + COPY_SPAN, ()), (plan, PLAN, (ops, plan)),
                            (HERE / "lanes.vive", LANES, ()), (HERE / "layout.vive", LAYOUT, ()),
                            (fp, FLOAT + CONSTANTS + VECTOR_FLOAT, (fp,)), (selection, SELECTION, (selection,)),
                            (HERE / "shuffle.vive", SHUFFLE, (ops,)),
                            (HERE / "metadata.vive", METADATA, (ops,)),
                            (HERE / "ranges.vive", RANGES, ()), (components, ANALYSIS, (components,)),
                            (rewrite, RULES, (rewrite,)), (HERE / "commute.vive", COMMUTE, ()),
                            (HERE / "rewrite_matrix.vive", MATRIX, ()), (dispatch, DISPATCH, (dispatch,)),
                            (schedule, SCHEDULE, (schedule,)), (compile_ops, COMPILE, (compile_ops,)),
                            (construction, CONSTRUCTION, (construction,)), (lifetime, LIFETIME, (lifetime,)),
                            (buffers, BUFFERS, (buffers,)),
                            (legacy, LEGACY, (legacy,)), (storage, STORAGE, (storage,)),
                            (backends, BACKENDS + PORTABLE, (backends,)), (vector, VECTORS, (vector,)),
                            (executor, VECTOR_EXECUTE, (executor,)), (public, PUBLIC, (public,)),
                            (diagnostics, DIAGNOSTICS, (diagnostics,))])
