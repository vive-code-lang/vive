/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codecpar.h>
#include <codecpar_fields.h>
#include "libavutil/avassert.h"

typedef struct CpInput {
    uint8_t *const *extra;
    const int *extra_size;
    AVPacketSideData *const *sides;
    const int *count;
    const AVChannelLayout *layout;
} CpInput;
typedef struct CpOutput {
    uint8_t **extra;
    int *extra_size;
    AVPacketSideData **sides;
    int *count;
    AVChannelLayout *layout;
} CpOutput;
typedef struct CpTransfer {
    const AVCodecParameters *from_par;
    AVCodecParameters *to_par;
    const AVCodecContext *from_ctx;
    AVCodecContext *to_ctx;
    CpInput input;
    CpOutput output;
} CpTransfer;

#define CP_VIEW(obj) { &(obj)->extradata, &(obj)->extradata_size, &(obj)->coded_side_data, \
                       &(obj)->nb_coded_side_data, &(obj)->ch_layout }
#define CP_WORD(p) ((uint64_t)(uintptr_t)(p))
#define CP_STATUS(rc) ((uint64_t)(int64_t)(rc))
static inline AVCodecParameters *cp_record(uint64_t word) { return (AVCodecParameters *)(uintptr_t)word; }
static inline CpTransfer *cp_job(uint64_t word) { return (CpTransfer *)(uintptr_t)word; }
static inline AVPacketSideData *cp_entry(uint64_t word) { return (AVPacketSideData *)(uintptr_t)word; }
static inline uint8_t *cp_data(uint64_t word) { return (uint8_t *)(uintptr_t)word; }

bool ff_vive_cp_allocate(uint64_t *object) { *object = CP_WORD(av_mallocz(sizeof(AVCodecParameters))); return true; }
bool ff_vive_cp_take(uint64_t holder, uint64_t *object)
{
    AVCodecParameters **slot = (AVCodecParameters **)(uintptr_t)holder;
    *object = CP_WORD(*slot); *slot = NULL;
    return true;
}
bool ff_vive_cp_free(uint64_t object) { av_free(cp_record(object)); return true; }
bool ff_vive_cp_defaults(uint64_t object)
{
    AVCodecParameters *p = cp_record(object);
    memset(p, 0, sizeof(*p));
#define INIT(field, value) p->field = value;
    CP_DEFAULTS(INIT)
#undef INIT
    return true;
}
bool ff_vive_cp_release_extra(uint64_t object) { av_freep(&cp_record(object)->extradata); return true; }
bool ff_vive_cp_release_layout(uint64_t object) { av_channel_layout_uninit(&cp_record(object)->ch_layout); return true; }
bool ff_vive_cp_release_sides(uint64_t object)
{
    AVCodecParameters *p = cp_record(object);
    av_packet_side_data_free(&p->coded_side_data, &p->nb_coded_side_data);
    return true;
}
bool ff_vive_cp_scalar_record(uint64_t target, uint64_t source)
{
    AVCodecParameters *dst = cp_record(target);
    *dst = *cp_record(source);
    dst->ch_layout = (AVChannelLayout){0};
    dst->extradata = NULL;
    dst->extradata_size = 0;
    dst->coded_side_data = NULL;
    dst->nb_coded_side_data = 0;
    return true;
}
bool ff_vive_cp_dst(uint64_t job, uint64_t *object) { *object = CP_WORD(cp_job(job)->to_par); return true; }
bool ff_vive_cp_src(uint64_t job, uint64_t *object) { *object = CP_WORD(cp_job(job)->from_par); return true; }
bool ff_vive_cp_project(uint64_t raw, uint64_t direction, uint64_t group)
{
    CpTransfer *job = cp_job(raw);
#define TO_PAR(p, c) job->to_par->p = job->from_ctx->c;
#define TO_CTX(p, c) job->to_ctx->c = job->from_par->p;
#define PROJECT(fields) do { if (direction == 1) { fields(TO_PAR) } else { fields(TO_CTX) } } while (0)
    switch (group) {
    case 0: PROJECT(CP_COMMON); break;
    case 1: PROJECT(CP_GEOMETRY); break;
    case 2: PROJECT(CP_VIDEO); break;
    case 3: PROJECT(CP_SAMPLE_FORMAT); break;
    case 4: PROJECT(CP_AUDIO); break;
    }
#undef PROJECT
#undef TO_CTX
#undef TO_PAR
    return true;
}
bool ff_vive_cp_category(uint64_t raw, uint64_t *kind)
{
    CpTransfer *job = cp_job(raw);
    *kind = (unsigned)(job->to_par ? job->to_par->codec_type : job->from_par->codec_type);
    return true;
}
bool ff_vive_cp_copy_layout(uint64_t raw, uint64_t *status)
{
    CpTransfer *job = cp_job(raw);
    *status = CP_STATUS(av_channel_layout_copy(job->output.layout, job->input.layout));
    return true;
}
bool ff_vive_cp_context_delay(uint64_t raw)
{ AVCodecContext *ctx = cp_job(raw)->to_ctx; ctx->delay = ctx->initial_padding; return true; }
bool ff_vive_cp_extra_input(uint64_t raw, uint64_t *data, uint64_t *length, uint64_t *padding)
{
    const CpInput *view = &cp_job(raw)->input;
    *data = CP_WORD(*view->extra); *length = CP_STATUS(*view->extra_size); *padding = AV_INPUT_BUFFER_PADDING_SIZE;
    return true;
}
bool ff_vive_cp_padded_alloc(uint64_t length, uint64_t *data) { *data = CP_WORD(av_mallocz(length)); return true; }
bool ff_vive_cp_extra_output(uint64_t raw, uint64_t data, uint64_t length)
{
    CpOutput *view = &cp_job(raw)->output;
    *view->extra = cp_data(data); *view->extra_size = (int)length;
    return true;
}
bool ff_vive_cp_clear_extra(uint64_t raw)
{ CpOutput *view = &cp_job(raw)->output; av_freep(view->extra); *view->extra_size = 0; return true; }
bool ff_vive_cp_clear_sides(uint64_t raw)
{ CpOutput *view = &cp_job(raw)->output; av_packet_side_data_free(view->sides, view->count); return true; }
bool ff_vive_cp_side_input(uint64_t raw, uint64_t *table, uint64_t *count)
{ const CpInput *view = &cp_job(raw)->input; *table = CP_WORD(*view->sides); *count = CP_STATUS(*view->count); return true; }
bool ff_vive_cp_side_array(uint64_t raw, uint64_t count, uint64_t *table)
{
    CpOutput *view = &cp_job(raw)->output;
    *view->sides = av_calloc(count, sizeof(AVPacketSideData));
    *table = CP_WORD(*view->sides);
    return true;
}
bool ff_vive_cp_side_info(uint64_t table, uint64_t i, uint64_t *kind, uint64_t *data, uint64_t *length)
{ const AVPacketSideData *item = &cp_entry(table)[i]; *kind = (unsigned)item->type; *data = CP_WORD(item->data); *length = item->size; return true; }
bool ff_vive_cp_side_alloc(uint64_t length, uint64_t *data) { *data = CP_WORD(av_malloc(length)); return true; }
bool ff_vive_cp_side_publish(uint64_t raw, uint64_t table, uint64_t i, uint64_t kind, uint64_t data, uint64_t length)
{
    AVPacketSideData *item = &cp_entry(table)[i];
    item->type = (enum AVPacketSideDataType)kind; item->data = cp_data(data); item->size = length;
    ++*cp_job(raw)->output.count;
    return true;
}
bool ff_vive_cp_copy_bytes(uint64_t dst, uint64_t src, uint64_t count)
{
    uint64_t written;
    return vive_codecpar_bytes(cp_data(src), count, cp_data(dst), count, &written);
}
bool ff_vive_cp_nomem(uint64_t *status) { *status = CP_STATUS(AVERROR(ENOMEM)); return true; }

AVCodecParameters *avcodec_parameters_alloc(void)
{
    uint64_t object;
    av_assert0(vive_codecpar_alloc(&object));
    return cp_record(object);
}
void avcodec_parameters_free(AVCodecParameters **holder)
{
    uint64_t result;
    av_assert0(vive_codecpar_free(CP_WORD(holder), &result));
}
int avcodec_parameters_copy(AVCodecParameters *dst, const AVCodecParameters *src)
{
    CpTransfer job = { .from_par = src, .to_par = dst, .input = CP_VIEW(src), .output = CP_VIEW(dst) };
    uint64_t status;
    av_assert0(vive_codecpar_transfer(CP_WORD(&job), 0, &status));
    return (int)status;
}
int avcodec_parameters_from_context(AVCodecParameters *dst, const AVCodecContext *src)
{
    CpTransfer job = { .from_ctx = src, .to_par = dst, .input = CP_VIEW(src), .output = CP_VIEW(dst) };
    uint64_t status;
    av_assert0(vive_codecpar_transfer(CP_WORD(&job), 1, &status));
    return (int)status;
}
int avcodec_parameters_to_context(AVCodecContext *dst, const AVCodecParameters *src)
{
    CpTransfer job = { .from_par = src, .to_ctx = dst, .input = CP_VIEW(src), .output = CP_VIEW(dst) };
    uint64_t status;
    av_assert0(vive_codecpar_transfer(CP_WORD(&job), 2, &status));
    return (int)status;
}
