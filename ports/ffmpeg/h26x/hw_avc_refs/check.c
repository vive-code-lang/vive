/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VIVE_PROBE_SOURCE
#undef NDEBUG
#include <assert.h>

static uint32_t random_word(uint32_t *seed)
{
    *seed = *seed * 1664525u + 1013904223u;
    return *seed;
}

int main(void)
{
    FFHWBaseEncodePicture prev = {0}, cur = {0}, dpb[MAX_DPB_SIZE] = {0};
    PICTURE dir[MAX_DPB_SIZE] = {0}, current = {0};
    uint32_t seed = 173;
    cur.prev = &prev;
    cur.codec_priv = &current;
    current.frame_num = MAX_DPB_SIZE;
    for (int n=1; n<=MAX_DPB_SIZE; n++) {
        prev.nb_dpb_pics = n;
        for (int trial=0; trial<32; trial++) {
            current.pic_order_cnt = 2*(trial%(n+1))-1;
            for (int k=0; k<n; k++) {
                dir[k].frame_num = k;
                dir[k].pic_order_cnt = 2*((k+trial)%n);
                dpb[k].codec_priv = &dir[k];
                prev.dpb[k] = &dpb[k];
            }
            for (int k=n-1; k>0; k--) {
                unsigned j = random_word(&seed)%(k+1);
                FFSWAP(FFHWBaseEncodePicture *,prev.dpb[k],prev.dpb[j]);
            }
            for (int b=0; b<2; b++) {
                FFHWBaseEncodePicture *left[MAX_DPB_SIZE]={0}, *right[MAX_DPB_SIZE]={0};
                int count;
                cur.type = b ? FF_HW_PICTURE_TYPE_B : FF_HW_PICTURE_TYPE_P;
                if (!CHECKED && n == 1 && b) continue;
                ORDER(NULL,&cur,left,right,&count);
                assert(count==n);
                if (n==1 && b) {
                    // The specification swaps the first two entries only if both exist.
                    if (CHECKED) assert(left[0] == &dpb[0] && right[0] == &dpb[0]);
                    continue;
                }
                for (int i=0; i<count; i++) {
                    putchar(left[i]-dpb);
                    if (b) putchar(right[i]-dpb);
                }
            }
        }
    }
    return ferror(stdout);
}
