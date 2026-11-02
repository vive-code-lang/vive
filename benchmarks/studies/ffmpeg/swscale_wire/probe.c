#include "libavutil/cpu.h"
#define main original_geometry_main
#include "geometry_native.inc"
#undef main

static int wire(const AVFrame *frame, size_t bytes, const char *path) {
    FILE *file = fopen(path, "wb");
    if (!file) return 0;
    for (int y = 0; y < frame->height; ++y) {
        if (fwrite(frame->data[0] + y * frame->linesize[0], 1, bytes, file) != bytes) return 0;
    }
    return fclose(file) == 0;
}

int main(int argc, char **argv) {
    if (argc != 9 && argc != 13 && argc != 14) return 2;
    if (argc == 14 && strcmp(argv[13], "accurate")) return 2;
    int source_width = 32, source_height = 11, height = 9, mode = 0;
    if (argc >= 13) {
        source_width = atoi(argv[9]);
        source_height = atoi(argv[10]);
        height = atoi(argv[11]);
        mode = atoi(argv[12]);
    }
    const int width = atoi(argv[4]), src_fill = atoi(argv[5]), dst_fill = atoi(argv[6]);
    const int scalar = atoi(argv[7]), fmt = atoi(argv[8]);
    if (scalar) av_force_cpu_flags(0);
    AVFrame *src = frame(fmt, source_width, source_height), *stock = frame(fmt, width, height), *checked = frame(fmt, width, height);
    SwsContext *ctx = sws_alloc_context();
    uint64_t input_row, output_row, written = UINT64_MAX;
    if (!src || !stock || !checked || !ctx || !vive_sws_row_bytes(fmt, source_width, &input_row)
        || !vive_sws_row_bytes(fmt, width, &output_row)) return 3;
    if (src_fill >= 0) memset(src->data[0], src_fill, src->linesize[0] * source_height);
    if (dst_fill >= 0) {
        memset(stock->data[0], dst_fill, stock->linesize[0] * height);
        memset(checked->data[0], dst_fill, checked->linesize[0] * height);
    }
    if (!file_rows(src, argv[1], input_row, true)) return 4;
    ctx->threads = 1;
    ctx->flags = flags[mode];
    if (argc == 14) ctx->flags |= SWS_ACCURATE_RND;
    if (sws_scale_frame(ctx, stock, src) < 0) return 5;
    size_t ss = src->linesize[0], ds = checked->linesize[0];
    size_t ns = ss * (source_height - 1) + input_row, nd = ds * (height - 1) + output_row;
    if (!vive_sws_resize(src->data[0], ns, checked->data[0], nd, fmt, mode, source_width, source_height, width, height,
                         ss, ds, &written) || written != nd || live) return 6;
    if (!wire(stock, output_row, argv[2]) || !wire(checked, output_row, argv[3])) return 7;
    printf("%zu %zu %zu %" PRIu64 " %" PRIu64 "\n", ss, ds, ns, written, output_row);
    sws_free_context(&ctx);
    av_frame_free(&checked);
    av_frame_free(&stock);
    av_frame_free(&src);
    return 0;
}
