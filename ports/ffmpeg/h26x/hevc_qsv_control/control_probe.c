/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/qsvenc.h"
#include "libavutil/mastering_display_metadata.h"
#include "libavutil/mem.h"
#include "qhc-context.inc"

static int calls, fail_at, init_result, header_result, next_vps;
static char events[16], warning[256];
static int event_count;

static void save_log(void *ptr, int level, const char *fmt, va_list args)
{
    if (level == AV_LOG_WARNING)
        vsnprintf(warning, sizeof(warning), fmt, args);
}

static void *probe_mallocz(size_t size) { return ++calls == fail_at ? NULL : av_mallocz(size); }
static char *probe_strdup(const char *s) { return ++calls == fail_at ? NULL : av_strdup(s); }
static int probe_open(AVCodecContext *avctx, QSVEncContext *q)
{
    events[event_count++] = 'I';
    q->hevc_vps = next_vps;
    return init_result;
}
static int probe_reconstruct(QSVEncContext *q, AVCodecContext *avctx)
{
    events[event_count++] = 'H';
    return header_result;
}
static int probe_close(AVCodecContext *avctx, QSVEncContext *q)
{
    events[event_count++] = 'C';
    return 0;
}

#define av_mallocz probe_mallocz
#define av_strdup probe_strdup
#define ff_qsv_enc_init probe_open
#define generate_fake_vps probe_reconstruct
#define ff_qsv_enc_close probe_close
#if QSV_PROBE_CHECKED
#include <qsv_control_adapter.h>
#else
#include "qhc-functions.inc"
#endif
#undef av_mallocz
#undef av_strdup
#undef ff_qsv_enc_init
#undef generate_fake_vps
#undef ff_qsv_enc_close

static const AVRational coordinates[] = {
    {1,2}, {1,3}, {100001,100000}, {3,100000}, {1,100000}, {-1,3}, {-1,100000},
    {0,1}, {0,0}, {-1,0}, {1,0}, {INT_MAX,1}, {INT_MIN,1}, {55,-61},
    {1001,1000}, {900000,1}, {INT_MAX,INT_MAX - 1}
};

static void test_frame(int seq, int rate, int mask, int fail, int round)
{
    static const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    AVCodecContext avctx = {0};
    QSVHEVCEncContext priv = {0};
    mfxExtBuffer sentinel = {0}, *list[4] = {&sentinel, NULL, NULL, NULL};
    mfxEncodeCtrl ctrl = {0};
    AVFrame *frame = av_frame_alloc();
    if (!frame) exit(2);
    if (mask & 1) {
        AVMasteringDisplayMetadata *md = av_mastering_display_metadata_create_side_data(frame);
        if (!md) exit(2);
        md->has_primaries = mask & 2;
        md->has_luminance = mask & 4;
        for (int i = 0; i < 10; i++) {
            AVRational v = coordinates[(seq + 3 * i) % FF_ARRAY_ELEMS(coordinates)];
            if (i < 6) md->display_primaries[i / 2][i % 2] = v;
            else if (i < 8) md->white_point[i - 6] = v;
            else if (i == 8) md->max_luminance = v;
            else md->min_luminance = v;
        }
    }
    if (mask & 8) {
        AVContentLightMetadata *cl = av_content_light_metadata_create_side_data(frame);
        if (!cl) exit(2);
        const unsigned values[] = {0, 1, 65534, 65535, 65536, UINT_MAX};
        cl->MaxCLL = values[seq % FF_ARRAY_ELEMS(values)];
        cl->MaxFALL = values[(seq + 3) % FF_ARRAY_ELEMS(values)];
    }
    priv.qsv.ver.Major = rate == 0 ? 0 : rate <= 3 ? 1 : 2;
    priv.qsv.ver.Minor = rate == 1 ? 24 : rate == 2 ? 25 : rate == 3 ? 31 : 0;
    avctx.priv_data = &priv;
    ctrl.ExtParam = list;
    ctrl.NumExtParam = 1;
    calls = 0;
    fail_at = fail;
    fesetround(modes[round]);
    feclearexcept(FE_ALL_EXCEPT);
    int ret = qsv_hevc_set_encode_ctrl(&avctx, mask & 16 ? NULL : frame, &ctrl);
    int raised = fetestexcept(FE_ALL_EXCEPT);
    printf("F %d %d %d %d %d: %d %d %u %d", seq, rate, mask, fail, round, ret, calls, ctrl.NumExtParam, raised);
    for (int i = 1; i < ctrl.NumExtParam; i++) {
        const uint8_t *b = (const uint8_t *)list[i];
        putchar(' ');
        for (unsigned j = 0; j < list[i]->BufferSz; j++) printf("%02x", b[j]);
        av_free(list[i]);
    }
    putchar('\n');
    av_frame_free(&frame);
}

static void test_open(int plugin, int override, int fail, int session, int has, int header, int interval)
{
    AVCodecContext ctx = {0};
    QSVHEVCEncContext priv = {0};
    priv.load_plugin = plugin;
    priv.qsv.load_plugins = av_strdup(override ? "user-plugin" : "");
    priv.qsv.idr_interval = interval;
    priv.qsv.hevc_vps = !has;
    ctx.priv_data = &priv;
    calls = event_count = 0;
    warning[0] = 0;
    fail_at = fail;
    init_result = session;
    header_result = header;
    next_vps = has;
    int ret = qsv_enc_init(&ctx);
    events[event_count] = 0;
    warning[strcspn(warning, "\n")] = 0;
    printf("I %d %d %d %d %d %d %d: %d %d %d %d %s %s %s\n", plugin, override, fail,
           session, has, header, interval, ret, calls, priv.qsv.idr_interval,
           priv.qsv.set_encode_ctrl_cb == qsv_hevc_set_encode_ctrl,
           priv.qsv.load_plugins ? priv.qsv.load_plugins : "(null)", events, warning);
    av_free(priv.qsv.load_plugins);
}

int main(void)
{
    av_log_set_callback(save_log);
    for (int seed = 0; seed < FF_ARRAY_ELEMS(coordinates); seed++)
        for (int round = 0; round < 4; round++)
            for (int fail = 0; fail < 3; fail++)
                test_frame(seed, 2, 15, fail, round);
    for (int rate = 0; rate < 5; rate++)
        for (int mask = 0; mask < 32; mask++)
            test_frame(mask, rate, mask, 0, 0);
    for (int plugin = 0; plugin <= 2; plugin++)
        for (int override = 0; override < 2; override++)
            for (int fail = 0; fail < 2; fail++)
                for (int session = 0; session < 2; session++)
                    for (int has = 0; has < 2; has++)
                        for (int header = 0; header < 2; header++)
                            test_open(plugin, override, fail, session ? -71 : 0, has,
                                      header ? -22 : 0, header ? -1 : 8);
    return 0;
}
