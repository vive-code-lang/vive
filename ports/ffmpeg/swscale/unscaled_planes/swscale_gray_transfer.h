/* SPDX-License-Identifier: LGPL-2.1-or-later */

static int vive_gray_slice(SwsInternal *c, int from_float, const uint8_t *src, int sp,
                           uint8_t *dst, int dp, int width, int rows)
{
    /* The original typed float increment truncates its pitch to float lanes. */
    int si = from_float ? (sp >> 2) * 4 : sp;
    int di = from_float ? dp : (dp >> 2) * 4;
    VivePlaneSpan in = vive_plane_span(rows, si, (size_t)width * (from_float ? 4 : 1));
    VivePlaneSpan out = vive_plane_span(rows, di, (size_t)width * (from_float ? 1 : 4));
    uint8_t *target = dst + out.low;
    FFViveOverlapView v = ff_vive_overlap_view(src + in.low, in.len, target, out.len);
    const uint8_t *table = (const uint8_t *)c->uint2float_lut;
    av_assert0(vive_sws_gray_float_plane(v.prefix, v.before, v.suffix, v.after, table,
                                        sizeof(c->uint2float_lut), target, out.len, v.middle, v.shared,
                                        -in.low, si, -out.low, di, width, rows, from_float, HAVE_BIGENDIAN));
    return rows;
}

static int uint_y_to_float_y_wrapper(SwsInternal *c, const uint8_t *const src[], const int sp[],
                                     int y, int rows, uint8_t *const dst[], const int dp[])
{
    return vive_gray_slice(c, 0, src[0], sp[0], dst[0] + (ptrdiff_t)y * dp[0], dp[0], c->opts.src_w, rows);
}

static int float_y_to_uint_y_wrapper(SwsInternal *c, const uint8_t *const src[], const int sp[],
                                     int y, int rows, uint8_t *const dst[], const int dp[])
{
    return vive_gray_slice(c, 1, src[0], sp[0], dst[0] + (ptrdiff_t)y * dp[0], dp[0], c->opts.src_w, rows);
}

static int packedCopyWrapper(SwsInternal *c, const uint8_t *const src[], const int sp[],
                             int y, int rows, uint8_t *const dst[], const int dp[])
{
    const int bytes = FFMIN(FFABS((int64_t)sp[0]), FFABS((int64_t)dp[0]));
    int visible = FFMIN(bytes, av_image_get_linesize(c->opts.src_format, c->opts.src_w, 0));
    uint8_t *target = dst[0] + (ptrdiff_t)y * dp[0];
    VivePlaneSpan in = vive_frame_plane_span(ff_vive_sws_frame(c, 0), 0, src[0],
                                             vive_plane_span(rows, sp[0], visible),
                                             vive_plane_span(rows, sp[0], bytes));
    VivePlaneSpan out = vive_frame_plane_span(ff_vive_sws_frame(c, 1), 0, target,
                                              vive_plane_span(rows, dp[0], visible),
                                              vive_plane_span(rows, dp[0], bytes));
    vive_copy_plane_window(src[0], in, sp[0], target, out, dp[0], bytes, rows);
    return rows;
}
