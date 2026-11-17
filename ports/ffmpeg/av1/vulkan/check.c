/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Capture real AV1 Vulkan callbacks without requiring a GPU or a loader. */
#include VIVE_VK_IMPLEMENTATION
#undef NDEBUG
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

static int fail, prepared, submitted;
static uint32_t offsets[MAX_TILES];
static AVBufferRef session;

static void bytes(const void *data, size_t size) { if (fwrite(data, 1, size, stdout) != size) abort(); }
static void word(uint32_t value) { bytes(&value, sizeof(value)); }

static void sequence(const StdVideoAV1SequenceHeader *src)
{
    StdVideoAV1SequenceHeader s = *src;
    s.pColorConfig = NULL;
    s.pTimingInfo = NULL;
    bytes(&s, sizeof(s));
    bytes(src->pColorConfig, sizeof(*src->pColorConfig));
    bytes(src->pTimingInfo, sizeof(*src->pTimingInfo));
}

void av_log(void *avcl, int level, const char *fmt, ...) { }
int ff_vk_decode_init(AVCodecContext *a) { return 0; }
int ff_vk_decode_uninit(AVCodecContext *a) { return 0; }
int ff_vk_update_thread_context(AVCodecContext *a, const AVCodecContext *b) { return 0; }
int ff_vk_frame_params(AVCodecContext *a, AVBufferRef *b) { return 0; }
int ff_vk_params_invalidate(AVCodecContext *a, int t, const uint8_t *b, uint32_t n) { return 0; }
void ff_vk_decode_free_frame(AVHWDeviceContext *d, FFVulkanDecodePicture *p) { }

int ff_vk_decode_prepare_frame(FFVulkanDecodeContext *d, AVFrame *f, FFVulkanDecodePicture *p,
                               int current, int allocate)
{
    word(1); word(f->pts); word(current); word(allocate);
    p->view.ref[0] = (VkImageView)(uintptr_t)(0x100 + f->pts);
    p->view.out[0] = (VkImageView)(uintptr_t)(0x200 + f->pts);
    return ++prepared == fail ? AVERROR(ENOMEM) : 0;
}

int ff_vk_decode_add_slice(AVCodecContext *av, FFVulkanDecodePicture *p, const uint8_t *data,
                           size_t size, int startcode, uint32_t *count, const uint32_t **out)
{
    word(2); word(*count); word(size); bytes(data, size);
    if (++submitted == fail) return AVERROR(ENOMEM);
    offsets[*count] = p->slices_size;
    (*count)++;
    p->slices_size += size;
    *out = offsets;
    return 0;
}

int ff_vk_decode_create_params(AVBufferRef **out, void *logctx, FFVulkanDecodeShared *common,
                               const VkVideoSessionParametersCreateInfoKHR *info)
{
    const VkVideoDecodeAV1SessionParametersCreateInfoKHR *p = info->pNext;
    word(3); sequence(p->pStdSequenceHeader);
    if (fail == 12) return AVERROR(EIO);
    *out = &session;
    return 0;
}

int ff_vk_decode_frame(AVCodecContext *av, AVFrame *f, FFVulkanDecodePicture *p,
                       AVFrame *refs[], FFVulkanDecodePicture *pictures[])
{
    const VkVideoDecodeAV1PictureInfoKHR *info = p->decode_info.pNext;
    word(4); word(f->pts); word(info->tileCount);
    for (unsigned i = 0; i < p->decode_info.referenceSlotCount; i++) {
        word(refs[i]->pts);
        word((uintptr_t)pictures[i]->view.ref[0]);
    }
#ifdef VK_KHR_video_maintenance2
    if (info->pNext) {
        const VkVideoDecodeAV1InlineSessionParametersInfoKHR *inline_info = info->pNext;
        word(5); sequence(inline_info->pStdSequenceHeader);
    }
#endif
    return fail == 13 ? AVERROR(EIO) : 0;
}

typedef struct Input {
    AVCodecContext av;
    AVCodecInternal internal;
    AV1DecContext s;
    AV1RawFrameHeader frame;
    AV1RawSequenceHeader seq;
    FFVulkanDecodeContext dec;
    FFVulkanDecodeShared shared;
    AVFrame images[9];
    AV1VulkanDecodePicture pictures[9];
    TileGroupInfo sizes[8];
} Input;

static void pattern(void *object, size_t size, uint32_t seed)
{
    for (size_t i = 0; i < size; i++) {
        seed = seed * 1664525u + 1013904223u;
        ((uint8_t *)object)[i] = seed >> 24;
    }
}

static void setup(Input *in, unsigned n)
{
    memset(in, 0, sizeof(*in));
    in->av.internal = &in->internal;
    in->av.priv_data = &in->s;
    in->internal.hwaccel_priv_data = &in->dec;
    in->dec.shared_ctx = &in->shared;
    in->dec.dedicated_dpb = n & 1;
    in->dec.quirk_av1_offset = (n >> 1) & 1;
    in->shared.common.layered_dpb = (n >> 2) & 1;
    if (n & 8) in->shared.s.extensions = FF_VK_EXT_VIDEO_MAINTENANCE_2;
    if (n % 5 == 0) in->dec.session_params = &session;
    if (n % 3 == 0) in->av.export_side_data = AV_CODEC_EXPORT_DATA_FILM_GRAIN;
    in->s.raw_seq = &in->seq;
    in->s.raw_frame_header = &in->frame;
    in->s.tile_group_info = in->sizes;
    pattern(&in->seq, sizeof(in->seq), n+11);
    pattern(&in->frame, sizeof(in->frame), n+25);
    in->seq.use_128x128_superblock = n & 1;
    in->seq.color_config.twelve_bit = n % 3 == 0;
    in->seq.color_config.high_bitdepth = n % 3 != 1;
    for (unsigned i = 0; i < 3; i++) in->frame.lr_type[i] = (n+i) % 4;
    for (unsigned i = 0; i < 8; i++) {
        for (unsigned bit = 0; bit < 8; bit++) in->frame.feature_enabled[i][bit] &= 1;
        in->sizes[i].tile_offset = i*3;
        in->sizes[i].tile_size = i+1;
    }
    for (unsigned i = 0; i < 9; i++) {
        AV1Frame *p = i == 8 ? &in->s.cur_frame : &in->s.ref[i];
        p->raw_frame_header = &in->frame;
        p->f = i == 8 || (i+n)%4 ? &in->images[i] : NULL;
        p->hwaccel_picture_private = p->f ? &in->pictures[i] : NULL;
        in->images[i].pts = i;
        in->images[i].width = 100+i*11;
        in->images[i].height = 77+i*5;
        in->pictures[i].frame_id_set = i == 8 ? (n & 1) : 1;
        in->pictures[i].frame_id = (n+i)%6;
        pattern(p->order_hints, sizeof(p->order_hints), n+3*i);
        for (unsigned bit = 0; bit < 8; bit++) p->ref_frame_sign_bias[bit] = (n >> bit) & 1;
        if (i < 7) in->frame.ref_frame_idx[i] = (2*i+n)%8;
    }
    pattern(&in->s.cur_frame.film_grain, sizeof(in->s.cur_frame.film_grain), 126*n);
    in->s.cur_frame.film_grain.apply_grain = n & 1;
    pattern(in->s.cur_frame.gm_type, sizeof(in->s.cur_frame.gm_type), n+1);
    pattern(in->s.cur_frame.gm_params, sizeof(in->s.cur_frame.gm_params), 3*n+8);
}

static void picture(const AV1VulkanDecodePicture *p)
{
    StdVideoDecodeAV1PictureInfo info = p->std_pic_info;
    word(!!info.pFilmGrain);
    info.pTileInfo = NULL; info.pQuantization = NULL; info.pSegmentation = NULL;
    info.pLoopFilter = NULL; info.pCDEF = NULL; info.pLoopRestoration = NULL;
    info.pGlobalMotion = NULL; info.pFilmGrain = NULL;
    bytes(&info, sizeof(info));
    bytes(&p->quantization, sizeof(p->quantization));
    bytes(&p->segmentation, sizeof(p->segmentation));
    bytes(&p->loop_filter, sizeof(p->loop_filter));
    bytes(&p->cdef, sizeof(p->cdef));
    bytes(&p->loop_restoration, sizeof(p->loop_restoration));
    bytes(&p->global_motion, sizeof(p->global_motion));
    bytes(&p->film_grain, sizeof(p->film_grain));
    bytes(p->width_in_sbs_minus1, sizeof(p->width_in_sbs_minus1));
    bytes(p->height_in_sbs_minus1, sizeof(p->height_in_sbs_minus1));
    bytes(p->mi_col_starts, sizeof(p->mi_col_starts)); bytes(p->mi_row_starts, sizeof(p->mi_row_starts));
    bytes(p->av1_pic_info.referenceNameSlotIndices, sizeof(p->av1_pic_info.referenceNameSlotIndices));
    bytes(&p->std_ref, sizeof(p->std_ref)); bytes(p->std_refs, sizeof(p->std_refs));
    word(p->frame_id); word(p->frame_id_set); word(p->ref_frame_sign_bias_mask);
    word(p->vp.decode_info.referenceSlotCount); word(p->vp.ref.baseArrayLayer);
    for (unsigned i=0; i < p->vp.decode_info.referenceSlotCount; i++) {
        word(p->vp.ref_slots[i].slotIndex); word(p->vp.refs[i].baseArrayLayer);
    }
}

int main(int argc, char **argv)
{
    Input *in = malloc(sizeof(*in));
    assert(in);
    uint8_t data[32];
    pattern(data, sizeof(data), 7);
    if (argc == 2) {
        setup(in, 2);
        in->pictures[8].av1_pic_info.tileCount = MAX_TILES;
        int status = ff_av1_vulkan_hwaccel.decode_slice(&in->av, data, sizeof(data));
        assert(status == AVERROR(ENOSYS) && !submitted);
        free(in);
        return 0;
    }
    for (unsigned i = 0; i < 56; i++) {
        setup(in, i);
        fail = i%14; prepared = submitted = 0;
        int status = ff_av1_vulkan_hwaccel.start_frame(&in->av, NULL, NULL, 0);
        word(status); picture(&in->pictures[8]);
        if (status < 0) continue;
        if (i%6) {
            in->s.tg_end = 2;
            status = ff_av1_vulkan_hwaccel.decode_slice(&in->av, data, sizeof(data));
            word(status);
            if (status < 0) continue;
            in->s.tg_start = 3; in->s.tg_end = 7;
            status = ff_av1_vulkan_hwaccel.decode_slice(&in->av, data, sizeof(data));
            word(status);
            if (status < 0) continue;
        }
        bytes(in->pictures[8].tile_sizes, sizeof(in->pictures[8].tile_sizes));
        word(ff_av1_vulkan_hwaccel.end_frame(&in->av));
    }
    free(in);
    return 0;
}
