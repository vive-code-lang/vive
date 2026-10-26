/* Test adapter appended to a private copy of pinned h264_cavlc.c. It invokes
 * the real stock residual decoder with identity scan and no dequantization. */
int cavlc_synthetic(const uint8_t *src, int start, int limit, int nc, int max,
                    int32_t *words, int *count);
int cavlc_synthetic(const uint8_t *src, int start, int limit, int nc, int max,
                    int32_t *words, int *count) {
    H264Context h = {0};
    H264SliceContext sl = {0};
    GetBitContext gb;
    uint8_t scan[16];
    for (int i=0; i<16; ++i) scan[i]=i;
    h.pixel_shift=1; /* The stock DC path writes raw int32 levels. */
    memset(sl.non_zero_count_cache, nc < 0 ? 0 : nc, sizeof sl.non_zero_count_cache);
    ff_h264_decode_init_vlc();
    if (init_get_bits(&gb, src, limit)<0) return -1;
    skip_bits_long(&gb,start);
    if (decode_residual(&h,&sl,&gb,(int16_t *)words,LUMA_DC_BLOCK_INDEX,scan,NULL,max)<0) return -1;
    *count=sl.non_zero_count_cache[scan8[LUMA_DC_BLOCK_INDEX]];
    return get_bits_count(&gb);
}
