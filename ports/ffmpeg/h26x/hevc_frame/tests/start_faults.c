/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavcodec/hevc/hevcdec.h"
#include "libavcodec/internal.h"
#include "libavutil/film_grain_params.h"
#include <stdarg.h>
#include <stdio.h>

enum Action {
    SET_SPS = 1, FORMAT, PRIOR_OUTPUT, STREAM_SEI, NEW_REF, RPS, METADATA,
    GRAIN_BUFFER, GRAIN_PROPS, CURRENT_OUTPUT, HARDWARE,
    RETAIN, CLEAR_REFS, EXPORT_STREAM, ALPHA, SUPPORT, SELECT, WARNING,
    FIND_SETUP, FINISH, RELEASE, ERROR
};
enum Layout { BASE_ACTIVE, BASE_CHANGED, SECONDARY, NO_BASE, VPS_CHANGE,
              INHERIT_RANGE, RANGE_SIGNALLED, ALPHA_RANGE, WRONG_SIZE };

static HEVCContext decoder;
static HEVCLocalContext lc;
static AVCodecContext codec;
static AVCodecInternal internal;
static AVPacket packet;
static HEVCSPS wanted, primary;
static HEVCPPS requested, old_pps;
static HEVCVPS vps, old_vps;
static HEVCFrame current, prior;
static AVFrame output, grain;
static H2645SEIFilmGrainCharacteristics grain_params;
static uint8_t maps[5][128];
static unsigned column_width = 3;
static int scenario, failing, has_selection, model_supported;

struct Event { int action, a, b, c, d, e; };
struct History {
    struct Event events[40];
    int used, status, pps, sps, current, collocated, released, warning;
    int poc, tid0, recovery, no_rasl, slice, first_nal, limit, setup, flags, needs_grain, type;
    int format, width, height;
    int64_t grain_pts;
    uint8_t maps[5][128];
};
static struct History history;

static int event(enum Action action, int a, int b, int c, int d, int e)
{
    history.events[history.used++] = (struct Event){ action, a, b, c, d, e };
    return action == failing ? -(100 + (int)action) : 0;
}
#define NOTE(step) event(step, 0, 0, 0, 0, 0)

static int install(HEVCLayerContext *l, const HEVCSPS *p)
{
    int ret = event(SET_SPS, !!p, 0, 0, 0, 0);
    if (!p || ret == 0)
        l->sps = p;
    return ret;
}
static void retain(HEVCContext *s, const HEVCPPS *p)
{
    s->pps = p;
    NOTE(RETAIN);
}
static int pick_format(HEVCContext *s)
{
    s->layers_active_decode = 3;
    s->layers_active_output = 2;
    return NOTE(FORMAT);
}
static int queue_frames(int decode, int display, int reorder, int maximum, int discard)
{
    return event(maximum ? CURRENT_OUTPUT : PRIOR_OUTPUT, decode, display, reorder, maximum, discard);
}
static int create_frame(HEVCContext *s, HEVCLayerContext *l, int poc)
{
    int ret = event(NEW_REF, poc, 0, 0, 0, 0);
    if (!ret) {
        s->cur_frame = l->cur_frame = &current;
        s->collocated_ref = NULL;
    }
    return ret;
}
static int copy_props(AVFrame *dst, const AVFrame *src)
{
    int ret = NOTE(GRAIN_PROPS);
    if (!ret)
        dst->pts = src->pts;
    return ret;
}
static void release(HEVCFrame *ref)
{
    history.released = ref == &prior ? 1 : 2;
    NOTE(RELEASE);
}
static void log_error(void *ctx, int level, const char *fmt, ...)
{
    char message[96];
    va_list args;
    va_start(args, fmt);
    vsnprintf(message, sizeof(message), fmt, args);
    va_end(args);
    int kind = strstr(message, "VPS") ? 0 : strstr(message, "starts") ? 1 :
               strstr(message, "unsupported") ? 2 : 3;
    event(ERROR, kind, 0, 0, 0, 0);
}

#define av_log log_error
#define av_log_once(c, w, d, shown, msg) (NOTE(WARNING), *(shown) = 1)
#define av_refstruct_replace(dst, src) retain(&decoder, src)
#define set_sps(s, l, p) install(l, p)
#define ff_hevc_clear_refs(l) NOTE(CLEAR_REFS)
#define export_stream_params(s, p) NOTE(EXPORT_STREAM)
#define get_format(s, p) pick_format(s)
#define ff_hevc_is_alpha_video(s) (NOTE(ALPHA), scenario == ALPHA_RANGE)
#define ff_hevc_output_frames(s, d, o, r, m, discard) queue_frames(d, o, r, m, discard)
#define export_stream_params_from_sei(s) NOTE(STREAM_SEI)
#define ff_hevc_set_new_ref(s, l, poc) create_frame(s, l, poc)
#define ff_hevc_frame_rps(s, l) NOTE(RPS)
#define set_side_data(s) NOTE(METADATA)
#define ff_h274_film_grain_params_supported(model, fmt) (NOTE(SUPPORT), model_supported)
#define av_film_grain_params_select(f) (NOTE(SELECT), has_selection ? (const AVFilmGrainParams *)&grain : NULL)
#define ff_thread_get_buffer(c, f, flags) NOTE(GRAIN_BUFFER)
#define av_frame_copy_props(dst, src) copy_props(dst, src)
#define FF_HW_CALL(c, method, buf, p, size) NOTE(HARDWARE)
#define find_finish_setup_nal(s) (NOTE(FIND_SETUP), 3u)
#define ff_thread_finish_setup(c) NOTE(FINISH)
#define ff_hevc_unref_frame(frame, flags) release(frame)
#define hevc_frame_start stock_frame_start
#include "stock_start.inc"
#undef hevc_frame_start
#include "frame_adapter.h"

static HEVCLayerContext *prepare(int seed)
{
    memset(&history, 0, sizeof(history));
    memset(&decoder, 0, sizeof(decoder));
    memset(&codec, 0, sizeof(codec));
    memset(&requested, 0, sizeof(requested));
    memset(&wanted, 0, sizeof(wanted));
    memset(&primary, 0, sizeof(primary));
    memset(&output, 0, sizeof(output));
    memset(&grain, 0, sizeof(grain));
    memset(&current, 0, sizeof(current));
    memset(maps, 0xa5, sizeof(maps));
    int which = scenario < SECONDARY ? 0 : 1;
    HEVCLayerContext *l = &decoder.layers[which];
    decoder.local_ctx = &lc;
    lc.end_of_tiles_x = -1;
    decoder.avctx = &codec;
    codec.internal = &internal;
    internal.in_pkt = &packet;
    codec.hwaccel = seed % 5 ? NULL : (void *)&packet;
    codec.export_side_data = seed % 7 ? 0 : AV_CODEC_EXPORT_DATA_FILM_GRAIN;
    decoder.pps = &old_pps;
    decoder.ps.pps_list[2] = &requested;
    decoder.sh.pps_id = 2;
    requested.sps = &wanted;
    requested.tiles_enabled_flag = seed & 1;
    requested.column_width = &column_width;
    wanted.vps = &vps;
    decoder.vps = scenario == VPS_CHANGE ? &old_vps : &vps;
    wanted.width = 24; wanted.height = 17;
    wanted.min_tb_width = 3; wanted.min_tb_height = 2;
    wanted.min_pu_width = 4; wanted.min_pu_height = 3;
    wanted.log2_ctb_size = 5; wanted.log2_min_cb_size = 3;
    wanted.pix_fmt = AV_PIX_FMT_YUV420P;
    wanted.max_sub_layers = 2;
    wanted.temporal_layer[1].num_reorder_pics = 2;
    wanted.temporal_layer[1].max_dec_pic_buffering = 5;
    primary = wanted;
    decoder.layers[0].sps = scenario == NO_BASE ? NULL : &primary;
    l->sps = scenario == BASE_ACTIVE ? &wanted : &primary;
    if (scenario == INHERIT_RANGE || scenario == RANGE_SIGNALLED)
        primary.pix_fmt = AV_PIX_FMT_YUVJ420P;
    if (scenario == RANGE_SIGNALLED)
        wanted.vui.common.video_signal_type_present_flag = 1;
    if (scenario == ALPHA_RANGE)
        wanted.pix_fmt = AV_PIX_FMT_YUVJ420P;
    if (scenario == WRONG_SIZE)
        primary.width++;
    l->bs_width = 4; l->bs_height = 5;
    l->horizontal_bs = maps[0]; l->vertical_bs = maps[1]; l->cbf_luma = maps[2];
    l->is_pcm = maps[3]; l->tab_slice_address = (int32_t *)maps[4];
    decoder.layers_active_decode = 1; decoder.layers_active_output = 1;
    decoder.nal_unit_type = seed % 32;
    decoder.last_eos = !!(seed & 2);
    decoder.sh.poc = seed % 13 - 9;
    decoder.temporal_id = seed % 3 ? 0 : 1;
    int recovery[] = { HEVC_RECOVERY_END, HEVC_RECOVERY_UNSPECIFIED, -12, 1 };
    decoder.recovery_poc = recovery[seed % 4]; decoder.no_rasl_output_flag = 17;
    decoder.sei.recovery_point.has_recovery_poc = !!(seed & 4);
    decoder.sei.recovery_point.recovery_poc_cnt = seed % 7 - 3;
    decoder.sh.no_output_of_prior_pics_flag = seed & 1;
    decoder.sh.slice_type = seed % 3;
    decoder.slice_idx = 11; decoder.first_nal_type = 92; decoder.poc_tid0 = -27;
    decoder.finish_setup_nal_idx = 2;
    l->cur_frame = seed % 2 ? &prior : NULL;
    decoder.cur_frame = decoder.collocated_ref = &prior;
    current.f = &output; current.frame_grain = &grain;
    output.flags = AV_FRAME_FLAG_KEY | AV_FRAME_FLAG_CORRUPT;
    output.width = wanted.width; output.height = wanted.height; output.format = wanted.pix_fmt; output.pts = -31;
    decoder.sei.common.film_grain_characteristics = seed % 3 ? &grain_params : NULL;
    grain_params.present = seed & 1;
    decoder.sei.common.aom_film_grain.enable = !!(seed & 2);
    model_supported = seed % 5 != 1; has_selection = seed % 5 != 2;
    return l;
}

static struct History run(int checked, int seed)
{
    HEVCLayerContext *l = prepare(seed);
    if (checked) {
        uint64_t code;
        if (!vive_hevc_frame_start((uintptr_t)&decoder, (uintptr_t)l, seed % 5, &code))
            abort();
        history.status = (int32_t)code;
    } else {
        history.status = stock_frame_start(&decoder, l, seed % 5);
    }
    history.pps = decoder.pps == &requested;
    history.sps = l->sps == &wanted ? 2 : l->sps == &primary ? 1 : 0;
    history.current = !!decoder.cur_frame | (!!l->cur_frame << 1);
    history.collocated = !!decoder.collocated_ref;
    history.warning = decoder.film_grain_warning_shown;
    history.poc = decoder.poc; history.tid0 = decoder.poc_tid0;
    history.recovery = decoder.recovery_poc; history.no_rasl = decoder.no_rasl_output_flag;
    history.slice = decoder.slice_idx; history.first_nal = decoder.first_nal_type;
    history.limit = lc.end_of_tiles_x; history.setup = decoder.finish_setup_nal_idx;
    history.flags = output.flags; history.type = output.pict_type; history.needs_grain = current.needs_fg;
    history.format = grain.format; history.width = grain.width; history.height = grain.height; history.grain_pts = grain.pts;
    memcpy(history.maps, maps, sizeof(maps));
    return history;
}

int main(void)
{
    unsigned total = 0, failures = 0, unwinds = 0, coverage = 0;
    for (scenario = BASE_ACTIVE; scenario <= WRONG_SIZE; scenario++) {
        for (int seed = 0; seed < 96; seed++) {
            for (failing = 0; failing <= HARDWARE; failing++) {
                struct History old = run(0, seed), new = run(1, seed);
                if (memcmp(&old, &new, sizeof(old))) {
                    fprintf(stderr, "picture start mismatch: layout %d seed %d fault %d, status %d/%d, events %d/%d\n",
                            scenario, seed, failing, old.status, new.status, old.used, new.used);
                    return 1;
                }
                for (int i = 0; i < old.used; i++)
                    if (failing != 0 && old.events[i].action == failing)
                        coverage |= 1u << failing;
                failures += old.status < 0;
                unwinds += old.released != 0;
                total++;
            }
        }
    }
    if (coverage != (2u << HARDWARE) - 2)
        return 1;
    printf("%u picture starts, %u rejected, %u owned frames released; all %u failure stages matched\n",
           total, failures, unwinds, HARDWARE);
    return 0;
}
