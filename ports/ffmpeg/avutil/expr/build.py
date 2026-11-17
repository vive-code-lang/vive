"""Compile the libavutil expression parser, evaluator, and public counters."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("expr_compact", "expr_number", "expr_parse", "expr_evaluate", "expr_count")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_expr.h", link / "vive_expr.h")
    lex = HERE / "lex.vive"
    parser = HERE / "parser.vive"
    evaluator = HERE / "evaluate.vive"
    floating = (HERE / "float.vive", runtime.parent / "std/ambient_f64.vive")
    conversion = runtime.parent / "std/native/float_to_int.vive"
    groups = (
        (lex, ROOTS[:2], (lex, *floating)),
        (parser, ("expr_parse",), (parser, lex, *floating)),
        (evaluator, ("expr_evaluate",), (evaluator, HERE / "arithmetic.vive", HERE / "random.vive", conversion, *floating)),
        (HERE / "count.vive", ("expr_count",), ()),
    )
    return archive_exports(link, compiler, runtime, cc, "vive_expr.h", "libvive_expr.a", groups,
                           ("-fno-math-errno",), asm_modules={evaluator: (conversion,)})
