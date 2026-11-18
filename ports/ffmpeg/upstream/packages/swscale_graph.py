from swscale.graph.build import (
    ANALYSIS, BACKENDS, BUFFERS, CHAIN, COMMUTE, COMPILE, CONSTRUCTION, COPY_SPAN, DIAGNOSTICS, DISPATCH, FLOAT, LANES, LAYOUT, LEGACY, LIFETIME, MATRIX,
    METADATA, PLAN, PLANE_FILL, PORTABLE, PUBLIC, RANGES, ROWS, RULES, SCHEDULE, SHUFFLE, STORAGE, VECTOR_EXECUTE, VECTOR_FLOAT, VECTORS, library,
)
from . import Package

package = Package(feature="swscale-graph", patch="swscale/graph/ffmpeg.patch",
                  caller="libswscale/graph", roots=(ROWS[0],) + COPY_SPAN + SCHEDULE + CONSTRUCTION + LIFETIME + BUFFERS + LEGACY, library=library,
                  configured_roots=(("CONFIG_UNSTABLE", COMPILE[0]),),
                  additional_callers=(("libswscale/swscale", PUBLIC),
                                      ("libswscale/swscale_unscaled", (ROWS[0],) + PLANE_FILL),
                                      ("libswscale/ops_memcpy", ROWS + PLAN + PLANE_FILL + COPY_SPAN),
                                      ("libswscale/ops_backend", LANES + LAYOUT + FLOAT + PORTABLE + (ROWS[0],)),
                                      ("libswscale/ops_chain", CHAIN), ("libswscale/ops_optimizer", SHUFFLE + RULES + MATRIX + COMMUTE),
                                      ("libswscale/ops", METADATA + RANGES + ANALYSIS + STORAGE + DIAGNOSTICS),
                                      ("libswscale/ops_dispatch", DISPATCH + BACKENDS + (ROWS[0],))),
                  caller_features=(("libswscale/x86/ops", ("ARCH_X86_64", "HAVE_X86ASM", "CONFIG_UNSTABLE"),
                                    VECTORS + VECTOR_FLOAT + VECTOR_EXECUTE),),
                  caller_conditions=(("libswscale/x86/ops", ("ARCH_X86_64", "HAVE_X86ASM", "CONFIG_UNSTABLE")),
                                     ("libswscale/ops_memcpy", "CONFIG_UNSTABLE"),
                                     ("libswscale/ops_backend", "CONFIG_UNSTABLE"),
                                     ("libswscale/ops_chain", "CONFIG_UNSTABLE"),
                                     ("libswscale/ops_optimizer", "CONFIG_UNSTABLE"),
                                     ("libswscale/ops", "CONFIG_UNSTABLE"),
                                     ("libswscale/ops_dispatch", "CONFIG_UNSTABLE")),
                  native_options=("--enable-filter=scale",))
