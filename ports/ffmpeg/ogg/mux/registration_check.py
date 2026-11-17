"""Compare checked Ogg FFOutputFormat/AVOption initializers under 64 native configurations."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from ogg.mux.registration import write_registration

FORMATS = ("ogg", "oga", "ogv", "spx", "opus")
FLAGS = ("CONFIG_OGV_MUXER", "CONFIG_SPX_MUXER", "CONFIG_OPUS_MUXER",
         "CONFIG_LIBVORBIS_ENCODER", "CONFIG_LIBTHEORA_ENCODER", "CONFIG_SMALL")

CLIENT = """
#include <stdio.h>
#include <string.h>
static const char *registry_name(void *context) { return ""; }
#define av_default_item_name registry_name
static int ogg_init(AVFormatContext *s) { return 0; }
static int ogg_write_header(AVFormatContext *s) { return 0; }
static int ogg_write_packet(AVFormatContext *s, AVPacket *p) { return 0; }
static int ogg_write_trailer(AVFormatContext *s) { return 0; }
static void ogg_free(AVFormatContext *s) { }
static int string_equal(const char *a, const char *b)
{
    return a && b ? !strcmp(a,b) : a == b;
}
static int same(const FFOutputFormat *a, const FFOutputFormat *b)
{
    if (!string_equal(a->p.name,b->p.name) || !string_equal(a->p.long_name,b->p.long_name) ||
        !string_equal(a->p.extensions,b->p.extensions) || !string_equal(a->p.mime_type,b->p.mime_type) ||
        a->p.flags != b->p.flags || a->p.audio_codec != b->p.audio_codec || a->p.video_codec != b->p.video_codec ||
        a->flags_internal != b->flags_internal || a->priv_data_size != b->priv_data_size ||
        a->init != b->init || a->write_header != b->write_header || a->write_packet != b->write_packet ||
        a->write_trailer != b->write_trailer || a->deinit != b->deinit) return 0;
    const AVClass *x = a->p.priv_class, *y = b->p.priv_class;
    if (!string_equal(x->class_name,y->class_name) || x->version != y->version || x->item_name != y->item_name)
        return 0;
    for (int i=0; ; i++) {
        const AVOption *l=x->option+i, *r=y->option+i;
        if (!string_equal(l->name,r->name)) return 0;
        if (!l->name) return 1;
        if (!string_equal(l->help,r->help) || l->offset != r->offset || l->type != r->type ||
            l->default_val.i64 != r->default_val.i64 || l->min != r->min || l->max != r->max ||
            l->flags != r->flags) return 0;
    }
}
"""


def define(name, value):
    return f"#undef {name.partition('(')[0]}\n#define {name} {value}\n"


def check(build, native, cc, work):
    upstream = (build / "src").resolve()
    source = (upstream / "libavformat/oggenc.c").read_text()
    options = source.index("static const AVOption options[]")
    callbacks = source.index("static void ogg_cleanup_stream(", options)
    definitions = source.index("#if CONFIG_OGG_MUXER", callbacks)
    (work / "stock.h").write_text(source[options:callbacks] + source[definitions:])
    write_registration(native, HERE / "registration.vive", work / "surface.h")
    unit = [source[:options], CLIENT]
    checks = []
    symbols = ["ff_" + fmt + "_muxer" for fmt in FORMATS] + ["options", "ogg_muxer_class"]
    for mask in range(64):
        config = {"CONFIG_OGG_MUXER": 1, "CONFIG_OGA_MUXER": 1}
        config.update((name, mask >> bit & 1) for bit, name in enumerate(FLAGS))
        unit.extend(define(name, value) for name, value in config.items())
        unit.append(define("NULL_IF_CONFIG_SMALL(value)", "NULL" if config["CONFIG_SMALL"] else "value"))
        for family in ("stock", "surface"):
            unit.extend(define(symbol, f"{symbol}_{mask}_{family}") for symbol in symbols)
            unit.extend(f"#undef VIVE_OGG_EXT_{fmt.upper()}\n" for fmt in FORMATS[2:])
            unit.append(f'#include "{family}.h"\n')
        for fmt in FORMATS:
            if config[f"CONFIG_{fmt.upper()}_MUXER"]:
                symbol = f"ff_{fmt}_muxer_{mask}"
                checks.append(f'if (!same(&{symbol}_stock, &{symbol}_surface)) '
                              f'{{ fprintf(stderr,"{fmt} configuration {mask}\\n"); return 1; }}')
    unit += ["int main(void) {\n", "\n".join(checks), "\nreturn 0; }\n"]
    path = work / "registry.c"
    path.write_text("".join(unit))
    exe = work / "registry"
    subprocess.run([cc, "-std=c17", "-w", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", upstream,
                    "-I", upstream / "libavformat", "-I", upstream / "compat/stdbit", path, "-o", exe],
                   check=True)
    subprocess.run([exe], check=True)
    print(f"{len(checks)} Ogg format descriptors matched in 64 configurations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured pristine FFmpeg 8.1.1 build directory")
    parser.add_argument("--native", type=Path, default=HERE.parents[3] / "core/.lake/build/bin/nativeC")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        check(args.stock.resolve(), args.native.resolve(), args.cc, Path(scratch))
