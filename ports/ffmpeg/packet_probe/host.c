/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <signal.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <libavformat/avformat.h>
#include <libavutil/error.h>
#include <libavutil/log.h>

/* One command, one host-selected input. No public Vive word is a host address. */
static const char *input;
static bool output_started;

extern bool vive_show_packets(uint64_t stream, uint64_t limit, uint64_t *count);

#ifdef VIVE_PACKET_TESTS
static void event(const char *action, const char *kind, uintptr_t id)
{
    if (getenv("VIVE_PACKET_TRACE"))
        fprintf(stderr, "VIVE_PACKET %s %s %" PRIxPTR "\n", action, kind, id);
}

/* A test process has one injected operation, selected by NAME:occurrence. */
static bool refuse(const char *site)
{
    const char *at = getenv("VIVE_PACKET_FAIL");
    size_t n = strlen(site);
    static unsigned calls;
    if (!at || strncmp(at, site, n) || at[n] != ':')
        return false;
    if (++calls != strtoul(at + n + 1, NULL, 10))
        return false;
    event("refuse", site, calls);
    return true;
}

static void check_empty(const AVPacket *pkt)
{
    if (pkt->buf || pkt->data || pkt->size || pkt->side_data || pkt->side_data_elems || pkt->opaque_ref)
        event("dirty", "packet", (uintptr_t)pkt);
}

static void unref_packet(AVPacket *pkt)
{
    /* Hold the actual primary buffer long enough to observe the packet's reference leave. */
    AVBufferRef *watch = pkt->buf ? av_buffer_ref(pkt->buf) : NULL;
    int before = watch ? av_buffer_get_ref_count(watch) : 0;
    av_packet_unref(pkt);
    if (watch && av_buffer_get_ref_count(watch) < before)
        event("buffer_unref", "packet", (uintptr_t)pkt);
    av_buffer_unref(&watch);
    check_empty(pkt);
}
#else
#define event(action, kind, id) ((void)(id))
#define refuse(site) false
#define check_empty(pkt) ((void)0)
#define unref_packet av_packet_unref
#endif

static bool failed(const char *what, int err)
{
    char text[AV_ERROR_MAX_STRING_SIZE];
    av_strerror(err, text, sizeof(text));
    fprintf(stderr, "vive-ffprobe: %s: %s\n", what, text);
    return false;
}

bool vp_open(uint64_t *out)
{
    AVFormatContext *ctx = NULL;
    AVDictionary *options = NULL;
    int err;
    if (refuse("open"))
        return failed("open", AVERROR(EIO));
    err = av_dict_set(&options, "protocol_whitelist", "file,pipe", 0);
    if (err >= 0)
        err = avformat_open_input(&ctx, input, NULL, &options);
    av_dict_free(&options);
    if (err < 0)
        return failed(input, err);
    *out = (uintptr_t)ctx;
    event("acquire", "demux", (uintptr_t)ctx);
    return true;
}

bool vp_info(uint64_t handle)
{
    int err = refuse("info") ? AVERROR(EIO) : avformat_find_stream_info((AVFormatContext *)(uintptr_t)handle, NULL);
    return err < 0 ? failed("stream information", err) : true;
}

bool vp_close(uint64_t handle)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)handle;
    avformat_close_input(&ctx);
    event("release", "demux", handle);
    return !refuse("close");
}

bool vp_alloc(uint64_t *out)
{
    AVPacket *pkt = refuse("alloc") ? NULL : av_packet_alloc();
    if (!pkt)
        return failed("packet allocation", AVERROR(ENOMEM));
    *out = (uintptr_t)pkt;
    event("acquire", "packet", (uintptr_t)pkt);
    return true;
}

bool vp_read(uint64_t demux, uint64_t packet, uint64_t *error)
{
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    check_empty(pkt);
    int ret = refuse("read") ? AVERROR(EIO) :
              av_read_frame((AVFormatContext *)(uintptr_t)demux, pkt);
    if (ret >= 0) {
        event("read", "packet", packet);
        return true;
    }
    check_empty(pkt);
    *error = ret != AVERROR_EOF;
    if (*error)
        return failed("packet read", ret);
    event("eof", "packet", packet);
    return false;
}

bool vp_fields(uint64_t handle, uint64_t *stream, uint64_t *pts, uint64_t *dts,
               uint64_t *duration, uint64_t *size, uint64_t *flags)
{
    const AVPacket *pkt = (const AVPacket *)(uintptr_t)handle;
    if (refuse("fields"))
        return failed("packet metadata", AVERROR(EIO));
    *stream = pkt->stream_index;
    *pts = pkt->pts;
    *dts = pkt->dts;
    *duration = pkt->duration;
    *size = pkt->size;
    *flags = pkt->flags;
    return true;
}

bool vp_unref(uint64_t handle)
{
    unref_packet((AVPacket *)(uintptr_t)handle);
    event("unref", "packet", handle);
    return !refuse("unref");
}

bool vp_free(uint64_t handle)
{
    AVPacket *pkt = (AVPacket *)(uintptr_t)handle;
    check_empty(pkt);
    av_packet_free(&pkt);
    event("release", "packet", handle);
    return !refuse("free");
}

bool vp_write(uint64_t count, uint64_t stream_index, uint64_t pts, uint64_t dts,
              uint64_t duration, uint64_t size, uint64_t flags)
{
    if (refuse("write"))
        return failed("packet output", AVERROR(EIO));
    if (!count) {
        fputs("{\"packets\":[\n", stdout);
        output_started = true;
    } else
        fputs(",\n", stdout);
    printf("{\"stream_index\":%" PRIu64, stream_index);
    if ((int64_t)pts != AV_NOPTS_VALUE)
        printf(",\"pts\":%" PRId64, (int64_t)pts);
    if ((int64_t)dts != AV_NOPTS_VALUE)
        printf(",\"dts\":%" PRId64, (int64_t)dts);
    if (duration)
        printf(",\"duration\":%" PRId64, (int64_t)duration);
    printf(",\"size\":\"%" PRIu64 "\",\"flags\":\"%c%c%c\"}", size,
           flags & AV_PKT_FLAG_KEY ? 'K' : '_', flags & AV_PKT_FLAG_DISCARD ? 'D' : '_',
           flags & AV_PKT_FLAG_CORRUPT ? 'C' : '_');
    return fflush(stdout) == 0 && !ferror(stdout);
}

static bool decimal(const char *s, uint64_t *out)
{
    char *end;
    if (*s < '0' || *s > '9')
        return false;
    errno = 0;
    *out = strtoull(s, &end, 10);
    return errno == 0 && !*end;
}

static int usage(void)
{
    fputs("usage: vive-ffprobe -show_packets -of json [-select_streams INDEX] "
          "[-read_intervals %+#COUNT] [-v error] [-i] INPUT\n", stderr);
    return 2;
}

int main(int argc, char **argv)
{
    uint64_t selected = UINT64_MAX, limit = UINT64_MAX, count;
    bool packets = false, json = false;
    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
        if (!strcmp(a, "-show_packets"))
            packets = true;
        else if (!strcmp(a, "-of") && i+1 < argc && !strcmp(argv[++i], "json"))
            json = true;
        else if (!strcmp(a, "-v") && i+1 < argc && !strcmp(argv[++i], "error"))
            continue;
        else if (!strcmp(a, "-select_streams") && i+1 < argc) {
            if (!decimal(argv[++i], &selected) || selected > INT_MAX)
                return usage();
        } else if (!strcmp(a, "-read_intervals") && i+1 < argc) {
            const char *arg = argv[++i];
            if (strncmp(arg, "%+#", 3) || !decimal(arg + 3, &limit))
                return usage();
        } else if (!strcmp(a, "-i") && i+1 < argc && !input)
            input = argv[++i];
        else if (!input && (a[0] != '-' || !strcmp(a, "-")))
            input = a;
        else
            return usage();
    }
    if (!input || !packets || !json)
        return usage();
    if (!strcmp(input, "-"))
        input = "pipe:0";
    signal(SIGPIPE, SIG_IGN);
    av_log_set_level(AV_LOG_ERROR);
    bool ok = vive_show_packets(selected, limit, &count);
    fputs(output_started ? "\n]}\n" : ok ? "{\"packets\":[]}\n" : "{}\n", stdout);
    bool written = fflush(stdout) == 0 && !ferror(stdout);
    return !(ok && written);
}
