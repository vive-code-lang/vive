"""Build a native control with the wire-order and arithmetic fixes isolated from Surface."""
def frame_source(s):
    def change(old,new):
        nonlocal s
        assert s.count(old)==1,old
        s=s.replace(old,new)
    change("decode_rice(gb, avctx->bits_per_raw_sample - 4)",
           "decode_rice(gb, (sconf->floating ? 24 : avctx->bits_per_raw_sample) - 4)")
    change("mantissa_temp = (uint64_t)a.mant * (uint64_t)b.mant;",
           "mantissa_temp = (a.mant | 0x800000) * (b.mant | 0x800000);")
    change("if (!sign) {","if (sign) {")
    change("return_val |= mantissa;","return_val |= mantissa & 0x7fffff;")
    change("    if (ra_frame) {\n        memset(last_acf_mantissa",
           "    if (!use_acf) memset(last_acf_mantissa, 0, avctx->ch_layout.nb_channels * sizeof(*last_acf_mantissa));\n"
           "    if (ra_frame || !ctx->frame_id) {\n        memset(last_acf_mantissa")
    change("        memset(last_shift_value,  0, avctx->ch_layout.nb_channels * sizeof(*last_shift_value) );\n"
           "        ff_mlz_flush_dict(ctx->mlz);",
           "        for (int ch=0; ch<avctx->ch_layout.nb_channels; ch++) last_shift_value[ch]=127;\n"
           "        if (ra_frame) ff_mlz_flush_dict(ctx->mlz);")
    change("        partA_flag   = get_bits1(gb);\n        shift_amp    = get_bits1(gb);",
           "        shift_amp    = get_bits1(gb);\n        partA_flag   = get_bits1(gb);")
    change("        //decode part B\n","        for (int j=0; j<frame_length; j++)\n"
           "            if ((!ctx->raw_samples[c][j] && !partA_flag) || (ctx->raw_samples[c][j] && !highest_byte))\n"
           "                raw_mantissa[c][j]=0;\n\n        //decode part B\n")
    change("    skip_bits_long(gb, 32); //num_bytes_diff_float", """    if (get_bits_left(gb) < 32) return AVERROR_INVALIDDATA;
    unsigned diff_bytes = get_bits_long(gb,32);
    if (diff_bytes > (unsigned)get_bits_left(gb)/8) return AVERROR_INVALIDDATA;
    if (!diff_bytes) return AVERROR_INVALIDDATA;
    unsigned diff_end = get_bits_count(gb) + diff_bytes * 8;""")
    change("    if (avctx->ch_layout.nb_channels * 8 > get_bits_left(gb))\n        return AVERROR_INVALIDDATA;", "")
    change("        if (use_acf) {\n            //acf_flag", """        if (get_bits_count(gb) + 4 + use_acf > diff_end) return AVERROR_INVALIDDATA;
        if (use_acf) {
            //acf_flag""")
    change("        align_get_bits(gb);\n    }\n    return 0;\n}\n\n\n/** Read the frame data.", """        align_get_bits(gb);
    }
    if (get_bits_count(gb)>diff_end) { skip_bits_long(gb,(int)diff_end-get_bits_count(gb)); return AVERROR_INVALIDDATA; }
    skip_bits_long(gb,(int)diff_end-get_bits_count(gb));
    return 0;
}


/** Read the frame data.""")
    return s


def mlz_source(s):
    start=s.index("    int tmp_code = 0;",s.index("static int input_code"))
    stop=s.index("\n}",start)
    return s[:start]+"    return get_bits_long(gb, len);"+s[stop:]
