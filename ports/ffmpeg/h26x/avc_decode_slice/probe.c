/* Compare the pinned slice driver and the registered Surface driver at their
 * common codec-service boundaries. Scripted leaf returns make damaged input,
 * allocation failure and the two halves of a field pair independently reachable. */
#include "config.h"
#include "config_components.h"
#include "libavutil/avassert.h"
#include "libavutil/internal.h"
#include "libavutil/mem.h"
#include "libavcodec/h264dec.h"
#include "libavcodec/cabac_functions.h"
#include <stdio.h>

enum EventKind { ALLOC, CABAC_INIT, CABAC_STATES, CABAC_MB, CAVLC_MB, RECONSTRUCT,
                 TERMINATE, FILTER, DRAW, PROGRESS, ER, LOG, FINISH };
enum Outcome { PICTURE, ALLOC_FAIL, INIT_FAIL, OVERLAP, BAD_MB, END_AT_MB,
               TRUNCATED, OVERREAD, EXCESS_DATA, SHORT_DATA, SKIP_RUN, DEBUG_OVERREAD };
typedef struct Event {
    int kind, args[5], state[12];
    char message[96];
} Event;
typedef struct Trace {
    Event *events;
    int room, count;
} Trace;

static H264Context h;
static H264SliceContext sl;
static AVCodecContext codec;
static AVFrame frame;
static PPS pps;
static uint8_t input[256], status_map[64];
static uint16_t slice_map[96];
static uint32_t types[96];
static int index2xy[64];
static int mode, at, calls, late_bits, cabac_started;
static Trace *trace;

static Event *event(int kind, int a, int b, int c, int d, int e)
{
    if (trace->count == trace->room) {
        trace->room = 2 * trace->room + 16;
        trace->events = av_realloc_array(trace->events, trace->room, sizeof(Event));
        if (!trace->events) abort();
    }
    Event *v = &trace->events[trace->count++];
    *v = (Event){ .kind = kind, .args = {a,b,c,d,e}, .state = {
        sl.mb_x, sl.mb_y, sl.deblocking_filter, sl.mb_skip_run, sl.is_complex,
        sl.mb_field_decoding_flag, sl.mb_mbaff, get_bits_count(&sl.gb),
        cabac_started ? (int)(sl.cabac.bytestream_end - sl.cabac.bytestream) : 0,
        sl.er->error_occurred, sl.linesize, sl.uvlinesize }};
    return v;
}

static void logged(void *ctx, int level, const char *fmt, va_list args)
{
    Event *v = event(LOG, level, 0, 0, 0, 0);
    vsnprintf(v->message, sizeof(v->message), fmt, args);
}
static int scratch(H264SliceContext *s, int pitch)
{
    event(ALLOC,pitch,0,0,0,0);
    return mode == ALLOC_FAIL ? AVERROR(ENOMEM) : 0;
}
static int cabac_init(CABACContext *c, const uint8_t *data, int n)
{
    event(CABAC_INIT, data-input, n,0,0,0);
    if (mode == INIT_FAIL) return AVERROR_INVALIDDATA;
    c->bytestream = data;
    c->bytestream_end = data + n;
    cabac_started = 1;
    return 0;
}
static void states(const H264Context *ctx, H264SliceContext *s)
{
    event(CABAC_STATES,0,0,0,0,0);
}
static int macroblock(int cabac)
{
    ++calls;
    event(cabac ? CABAC_MB : CAVLC_MB, calls,0,0,0,0);
    if (!cabac) {
        int left = 24;
        sl.mb_skip_run = -1;
        if (calls == at && mode == END_AT_MB) left = 0;
        if (calls == at && mode == SHORT_DATA) left = -1;
        if (calls == at && mode == SKIP_RUN) {left = 0; sl.mb_skip_run = 2;}
        if (calls > at && mode == SKIP_RUN) left = 0;
        if (calls == late_bits && mode != EXCESS_DATA && mode != SHORT_DATA) left = 0;
        if (calls == late_bits && mode == SHORT_DATA) left = -1;
        skip_bits_long(&sl.gb, get_bits_left(&sl.gb) - left);
    }
    return calls == at && mode == BAD_MB ? AVERROR(EIO) : 0;
}
static void reconstruct(const H264Context *ctx, H264SliceContext *s)
{
    event(RECONSTRUCT,0,0,0,0,0);
}
static int terminate(CABACContext *c)
{
    int distance = 8;
    if (calls >= at && (mode == TRUNCATED || mode == DEBUG_OVERREAD)) distance = -3;
    if (calls >= at && mode == OVERREAD) distance = -5;
    c->bytestream = c->bytestream_end - distance;
    event(TERMINATE,0,0,0,0,0);
    return mode == END_AT_MB && calls >= at;
}
static void filter(const H264Context *ctx, H264SliceContext *s, int x, int end)
{
    event(FILTER,x,end,0,0,0);
}
static void draw(const H264Context *ctx, H264SliceContext *s, int top, int lines)
{
    event(DRAW,top,lines,0,0,0);
}
static void progress(ThreadFrame *f, int last, int bottom)
{
    event(PROGRESS,last,bottom,0,0,0);
}
static void error_range(ERContext *er, int x0, int y0, int x1, int y1, int status)
{
    event(ER,x0,y0,x1,y1,status);
}

#define alloc_scratch_buffers scratch
#define ff_init_cabac_decoder cabac_init
#define ff_h264_init_cabac_states states
#define ff_h264_decode_mb_cabac(h,s) macroblock(1)
#define ff_h264_decode_mb_cavlc(h,s) macroblock(0)
#define ff_h264_hl_decode_mb reconstruct
#define get_cabac_terminate terminate
#define loop_filter filter
#define ff_h264_draw_horiz_band draw
#define ff_thread_report_progress progress
#define ff_er_add_slice error_range
#include "stock_slice_loop.h"
#include "avc_decode_slice_adapter.h"

static void trial(int k, int checked, Trace *target)
{
    trace = target;
    trace->count = calls = cabac_started = 0;
    uint32_t seed = (unsigned)k * 0x9e3779b9u + 0x85ebca6bu;
    seed ^= seed >> 16;
    const int kind = k / 12 % 4;
    mode = k % 12;
    const int field = kind == 1 || kind == 2;
    h.picture_structure = kind == 1 ? PICT_TOP_FIELD : kind == 2 ? PICT_BOTTOM_FIELD : PICT_FRAME;
    h.mb_aff_frame = kind == 3;
    h.mb_width = 1 + seed % 3;
    h.mb_height = (1 + (seed >> 2) % 3) << (kind != 0);
    h.mb_num = h.mb_width * h.mb_height;
    h.mb_stride = h.mb_width + 1;
    h.avctx = &codec;
    h.ps.pps = &pps;
    pps.cabac = k / 48 % 2;
    h.cur_pic_ptr = &h.cur_pic;
    h.cur_pic_ptr->f = &frame;
    frame.linesize[0] = 64 << (k / 96 & 1);
    frame.linesize[1] = frame.linesize[0]/2;
    h.pixel_shift = k / 96 & 1;
    int pos = scan8[15] - scan8[0];
    h.block_offset[15] = (4*(pos & 7) << h.pixel_shift) + 4*frame.linesize[0]*(pos >> 3);
    h.postpone_filter = seed >> 31;
    h.droppable = (seed >> 4 & 7) == 7;
    h.flags = seed & 32 ? AV_CODEC_FLAG_GRAY : 0;
    h.workaround_bugs = mode == TRUNCATED ? FF_BUG_TRUNCATED : 0;
    h.enable_er = (seed & 7) != 0;
    codec.active_thread_type = seed & 256 ? FF_THREAD_SLICE : 0;
    codec.err_recognition = seed & 128 ? AV_EF_AGGRESSIVE : 0;
    h.er.error_occurred = (seed >> 6 & 15) == 0;
    h.er.error_status_table = seed & 1024 ? status_map : NULL;
    h.er.mb_index2xy = index2xy;
    h.slice_table = slice_map + 2*h.mb_stride + 1;
    h.cur_pic.mb_type = types + 2*h.mb_stride + 1;
    sl.h264 = &h;
    sl.er = &h.er;
    sl.slice_num = 23;
    for (int i = 0; i < 64; i++) {
        index2xy[i] = i;
        status_map[i] = (seed + i) % 3 ? ER_MB_END | VP_START : ER_MB_ERROR;
    }
    for (int i = 0; i < 96; i++) {
        slice_map[i] = (seed + i) % 3 ? sl.slice_num : sl.slice_num - 1;
        types[i] = (seed + i) % 4 ? MB_TYPE_INTERLACED : 0;
    }
    sl.mb_x = sl.resync_mb_x = seed % h.mb_width;
    sl.mb_y = sl.resync_mb_y = field && h.picture_structure == PICT_BOTTOM_FIELD;
    late_bits = ((h.mb_height >> (kind != 0))*h.mb_width-sl.mb_x) << !!h.mb_aff_frame;
    at = 1 + (seed >> 14) % late_bits;
    sl.next_slice_idx = mode == OVERLAP ? sl.mb_y*h.mb_width + sl.mb_x + (seed >> 30 & 1) : h.mb_num;
    sl.deblocking_filter = 1 + (seed >> 5 & 1);
    sl.linesize = sl.uvlinesize = -9;
    sl.mb_field_decoding_flag = sl.mb_mbaff = seed >> 30 & 1;
    sl.is_complex = 3;
    sl.mb_skip_run = 11;
    init_get_bits(&sl.gb, input, 239);
    skip_bits_long(&sl.gb, seed % 8);
    int result = checked ? ff_vive_avc_decode_slice(&codec, &sl) : decode_slice(&codec,&sl);
    event(FINISH,result,0,0,0,0);
}

int main(void)
{
    Trace old = {0}, vive = {0};
    unsigned hist[FINISH+1] = {0}, failed = 0, cases = 0;
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(logged);
    for (int k = 0; k < 6144; k++) {
        trial(k, 0, &old);
        trial(k, 1, &vive);
        if (old.count != vive.count || memcmp(old.events, vive.events, old.count*sizeof(Event))) {
            fprintf(stderr,"case %d mode %d width %d height %d at %d: stock %d events vs Surface %d\n",
                    k,mode,h.mb_width,h.mb_height,at,old.count,vive.count);
            for (int i = 0; i < FFMIN(old.count,vive.count); i++) {
                Event *a = old.events+i, *b = vive.events+i;
                if (memcmp(a,b,sizeof(Event))) {
                    fprintf(stderr,"event %d expected kind %d got %d messages [%s][%s]\n",i,a->kind,b->kind,a->message,b->message);
                    for (int j = 0; j < 5; j++) fprintf(stderr," arg%d=%d/%d",j,a->args[j],b->args[j]);
                    for (int j = 0; j < 12; j++) fprintf(stderr," state%d=%d/%d",j,a->state[j],b->state[j]);
                    fputc('\n',stderr);break;
                }
            }
            return 1;
        }
        for (int i = 0; i < old.count; i++) hist[old.events[i].kind]++;
        failed += old.events[old.count-1].args[0] < 0;
        cases++;
    }
    printf("matched %u slice executions (%u early errors), %u CAVLC and %u CABAC macroblocks, "
           "%u reconstructions, %u terminations, %u filter spans, %u draw bands, "
           "%u progress notifications, %u error-resilience ranges and %u diagnostics\n",
           cases,failed,hist[CAVLC_MB],hist[CABAC_MB],hist[RECONSTRUCT],hist[TERMINATE],
           hist[FILTER],hist[DRAW],hist[PROGRESS],hist[ER],hist[LOG]);
    av_free(old.events);
    av_free(vive.events);
    return 0;
}
