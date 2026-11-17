/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise the pinned public parameter-record functions and the registered
 * NAL callbacks; the paired executables write independent observations. */
#include <stdio.h>
#include <string.h>
#include "libavcodec/videotoolbox.c"
#include "libavcodec/h264dec.h"
#include "libavcodec/hevc/hevcdec.h"
#include "libavcodec/hwaccel_internal.h"
#include "libavcodec/hwaccels.h"
#include "libavcodec/internal.h"
#include "libavcodec/vt_internal.h"
#include "libavutil/mem.h"

static AVCodecContext codec;
static AVCodecInternal internals;
static H264Context avc;
static SPS sequence;
static PPS picture;
static HEVCContext hevc;
static HEVCVPS vps[3];
static HEVCSPS sps[3];
static HEVCPPS pps[3];
static VTContext vt;
static uint32_t rng = 0xe833ac71;

static uint32_t draw(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 17;
    return rng ^= rng << 5;
}

static void fill(uint8_t *bytes, size_t size, unsigned pattern)
{
    for (size_t i = 0; i < size; i++) {
        uint32_t v = draw();
        bytes[i] = pattern == 0 ? 0 : pattern == 1 ? (i % 3 == 2 ? v & 7 : 0)
                                    : pattern == 2 ? (i % 8 >= 5 ? 0 : v) : v;
    }
}

static int record(CFDataRef data)
{
    if (!data) return 1;
    uint32_t size = CFDataGetLength(data);
    int bad = fwrite(&size, sizeof(size), 1, stdout) != 1 ||
              fwrite(CFDataGetBytePtr(data), 1, size, stdout) != size;
    CFRelease(data);
    return bad;
}

static int avc_records(void)
{
    codec.priv_data = &avc;
    avc.ps.sps = &sequence;
    avc.ps.pps = &picture;
    for (int i = 0; i < 2048; i++) {
        size_t s = i < 128 ? i : draw() % sizeof(sequence.data);
        size_t p = i < 128 ? 127 - i : draw() % sizeof(picture.data);
        fill(sequence.data, FFMAX(4, s), i & 3);
        fill(picture.data, p, (i >> 2) & 3);
        sequence.data_size = s;
        picture.data_size = p;
        memset(vt.sps, 0x7d, sizeof(vt.sps));
        internals.hwaccel_priv_data = i & 1 ? &vt : NULL;
        if (record(ff_videotoolbox_avcc_extradata_create(&codec)) ||
            fwrite(vt.sps, 1, sizeof(vt.sps), stdout) != sizeof(vt.sps)) return 1;
    }
    return 0;
}

static int hevc_records(void)
{
    static uint8_t stored[9][70], large[65535];
    static const uint32_t thresholds[] = {0, 1, 15, 16, 255, 256, 0xabc, 4095};
    codec.priv_data = &hevc;
    hevc.pps = pps;
    pps[0].sps = sps;
    sps[0].vps = vps;
    for (int i = 0; i < 768; i++) {
        PTLCommon *ptl = &vps[0].ptl.general_ptl;
        ptl->profile_space = draw() & 3;
        ptl->tier_flag = draw() & 1;
        ptl->profile_idc = draw() & 31;
        ptl->level_idc = draw();
        ptl->progressive_source_flag = draw() & 1;
        ptl->interlaced_source_flag = draw() & 1;
        ptl->non_packed_constraint_flag = draw() & 1;
        ptl->frame_only_constraint_flag = draw() & 1;
        for (int bit = 0; bit < 32; bit++) ptl->profile_compatibility_flag[bit] = draw() & 1;
        sps[0].vui.min_spatial_segmentation_idc = thresholds[i % 8];
        sps[0].bit_depth = 8 + draw() % 7;
        sps[0].bit_depth_chroma = 8 + draw() % 7;
        sps[0].chroma_format_idc = draw() & 3;
        sps[0].max_sub_layers = 1 + draw() % 7;
        sps[0].temporal_id_nesting = draw() & 1;
        pps[0].entropy_coding_sync_enabled_flag = (i >> 3) & 1;
        pps[0].tiles_enabled_flag = (i >> 4) & 1;
        for (int n = 0; n < 9; n++) fill(stored[n], sizeof(stored[n]), (i + n) & 3);
        for (int n = 0; n < 3; n++) {
            vps[n].data = stored[n];
            vps[n].data_size = (i + n) % 70;
            sps[n].data = stored[n + 3];
            sps[n].data_size = draw() % 70;
            pps[n].data = stored[n + 6];
            pps[n].data_size = draw() % 70;
        }
        for (int n = 0; n < HEVC_MAX_VPS_COUNT; n++) hevc.ps.vps_list[n] = i > 3 && draw() % 7 == 0 ? &vps[n % 3] : NULL;
        for (int n = 0; n < HEVC_MAX_SPS_COUNT; n++) hevc.ps.sps_list[n] = i > 3 && draw() % 8 == 0 ? &sps[n % 3] : NULL;
        for (int n = 0; n < HEVC_MAX_PPS_COUNT; n++) hevc.ps.pps_list[n] = i > 3 && draw() % 9 == 0 ? &pps[n % 3] : NULL;
        if (i >= 1 && i <= 3) {
            const int sizes[] = { 43690, 43691, 65535 };
            vps[0].data = large;
            vps[0].data_size = sizes[i - 1];
            hevc.ps.vps_list[HEVC_MAX_VPS_COUNT - 1] = vps;
        }
        if (record(ff_videotoolbox_hvcc_extradata_create(&codec))) return 1;
    }
    return 0;
}

static int packets(void)
{
    codec.priv_data = &avc;
    internals.hwaccel_priv_data = &vt;
    for (unsigned i = 0; i < 1024; i++) {
        int high_water = 0;
        memset(&vt, 0, sizeof(vt));
        avc.is_avc = i % 3;
        fill(sequence.data, 4, 3);
        fill(vt.sps, sizeof(vt.sps), i & 1 ? 0 : 3);
        for (unsigned j = 0; j < 12; j++) {
            uint8_t block[96];
            unsigned n = (i + j) % 11 ? draw() % sizeof(block) : j % 5;
            fill(block, sizeof(block), j & 3);
            int type = j & 1 ? H264_NAL_SPS : H264_NAL_PPS;
            if (j % 3 == 0) memcpy(block + 1, vt.sps, 3);
            int status;
            switch ((i + j) % 6) {
            case 0: status = ff_h264_videotoolbox_hwaccel.start_frame(&codec, NULL, block, n); break;
            case 1: status = ff_h264_videotoolbox_hwaccel.decode_params(&codec, type, block, n); break;
            case 2: status = ff_h264_videotoolbox_hwaccel.decode_slice(&codec, block, n); break;
            case 3: status = ff_hevc_videotoolbox_hwaccel.decode_slice(&codec, block, n); break;
            case 4: status = ff_videotoolbox_buffer_copy(&vt, block, n); break;
            default: status = ff_videotoolbox_buffer_append(&vt, block, n); break;
            }
            high_water = FFMAX(high_water, vt.bitstream_size);
            const int fields[] = { status, vt.bitstream_size, vt.allocated_size, vt.reconfig_needed, high_water };
            if (fwrite(fields, 1, sizeof(fields), stdout) != sizeof(fields) ||
                fwrite(vt.sps, 1, sizeof(vt.sps), stdout) != sizeof(vt.sps) ||
                (high_water && fwrite(vt.bitstream, 1, high_water, stdout) != (size_t)high_water))
                return 1;
        }
        av_freep(&vt.bitstream);
    }
    return 0;
}

static int esds_records(void)
{
    static uint8_t payload[16385];
    const int boundary[] = { 0, 1, 98, 99, 109, 110, 127, 128, 16354, 16355, 16383, 16384, 16385 };
    codec.extradata = payload;
    for (int i = 0; i < 512; i++) {
        int bytes = i < FF_ARRAY_ELEMS(boundary) ? boundary[i] : draw() % sizeof(payload);
        fill(payload, bytes, i & 3);
        codec.extradata_size = bytes;
        if (record(videotoolbox_esds_extradata_create(&codec))) return 1;
    }
    return 0;
}

static int allocation_limits(void)
{
    uint8_t payload[16] = { 1, 2, 3 };
    sequence.data_size = 4;
    picture.data_size = 2;
    memset(sequence.data, 127, 4);
    memset(picture.data, 127, 2);
    memset(&hevc.ps, 0, sizeof(hevc.ps));
    for (size_t limit = 1; limit <= 96; limit++) {
        VTContext chunk = { 0 };
        av_max_alloc(limit);
        codec.priv_data = &avc;
        memset(vt.sps, 0xa5, sizeof(vt.sps));
        internals.hwaccel_priv_data = &vt;
        CFDataRef a = ff_videotoolbox_avcc_extradata_create(&codec);
        codec.priv_data = &hevc;
        CFDataRef b = ff_videotoolbox_hvcc_extradata_create(&codec);
        codec.extradata = payload;
        codec.extradata_size = 7;
        CFDataRef e = videotoolbox_esds_extradata_create(&codec);
        int rc = ff_videotoolbox_buffer_copy(&chunk, payload, sizeof(payload));
        int append = ff_videotoolbox_buffer_append(&chunk, payload, sizeof(payload));
        int out[] = { !!a, !!b, !!e, rc, append, !!chunk.bitstream, chunk.allocated_size, chunk.bitstream_size };
        av_max_alloc(INT_MAX);
        if (a) CFRelease(a);
        if (b) CFRelease(b);
        if (e) CFRelease(e);
        av_freep(&chunk.bitstream);
        if (fwrite(out, 1, sizeof(out), stdout) != sizeof(out) ||
            fwrite(vt.sps, 1, sizeof(vt.sps), stdout) != sizeof(vt.sps)) return 1;
    }
    return 0;
}

static int pixel_formats(void)
{
    for (int fmt = AV_PIX_FMT_NONE; fmt < AV_PIX_FMT_NB; fmt++) {
        codec.sw_pix_fmt = fmt;
        const enum AVPixelFormat chosen = videotoolbox_best_pixel_format(&codec);
        if (fwrite(&chosen, sizeof(chosen), 1, stdout) != 1) return 1;
    }
    return 0;
}

int main(void)
{
    codec.internal = &internals;
    if (avc_records() || hevc_records() || packets() || esds_records() || allocation_limits() || pixel_formats()) return 1;
    fprintf(stderr, "2048 avcC records, 768 hvcC records, 512 MPEG-4 ES descriptors, 12288 packet transitions, 96 allocation limits and %d pixel formats\n", AV_PIX_FMT_NB + 1);
    return 0;
}
