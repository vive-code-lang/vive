/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Reuse the release decoder, independent pixel oracle and odd-stride cases.
   Its first real decoded frame also exercises a refusal after completed rows. */
#define vr_hflip_picture flip_with_partial_refusal
#include "recode/hflip_frame_check.c"
#undef vr_hflip_picture

int vr_hflip_picture(AVFrame *frame);
bool checked_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

static int refuse_at, row_calls;

bool vive_hflip_row(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
                    uint64_t pixels, uint64_t bytes, uint64_t *written)
{
    if (refuse_at && ++row_calls == refuse_at) {
        uint64_t sentinel = UINT64_MAX;
        bool ok = checked_row(src, src_len, dst, dst_len - 1, pixels, bytes, &sentinel);
        assert(!ok && sentinel == UINT64_MAX);
        return false;
    }
    return checked_row(src, src_len, dst, dst_len, pixels, bytes, written);
}

int flip_with_partial_refusal(AVFrame *frame)
{
    static bool exercised;
    if (!exercised) {
        exercised = true;
        AVFrame *held = av_frame_clone(frame);
        assert(held);
        /* Fill all luma rows and one chroma row before shortening the next. */
        refuse_at = frame->height + 2;
        assert(vr_hflip_picture(frame) == AVERROR(EINVAL));
        assert(row_calls == refuse_at);
        compare(held, frame, false);
        printf("{\"rows_completed_before_refusal\":%d,\"short_chroma_row\":2,"
               "\"held_frame_unchanged\":true}\n", row_calls - 1);
        refuse_at = 0;
        av_frame_free(&held);
    }
    /* The release fixture checks the retry and the held picture against
       independent stock pixels, then continues decoding through EOF. */
    return vr_hflip_picture(frame);
}
