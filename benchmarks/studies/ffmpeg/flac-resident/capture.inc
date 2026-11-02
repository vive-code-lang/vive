/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Inserted immediately before stock ff_lpc_calc_coefs in flacenc.c. */
{
    FILE *input = fopen(getenv("VIVE_FLAC_LPC_CAPTURE"), "ab");
    if (!input) abort();
    uint32_t header[] = { n, min_order, max_order, s->options.lpc_coeff_precision };
    fwrite(header, sizeof(*header), 4, input);
    fwrite(smp, sizeof(*smp), n, input);
    fclose(input);
}
