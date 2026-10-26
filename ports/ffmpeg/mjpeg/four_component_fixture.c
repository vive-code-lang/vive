/* Test fixture only. Feed four-channel samples to the independent libjpeg-turbo encoder. */
#include <stdio.h>
#include <stdlib.h>
#include <jpeglib.h>

int main(int argc, char **argv) {
    if (argc != 6)
        return 2;
    int bits = atoi(argv[1]), ycck = atoi(argv[2]), sampled = atoi(argv[3]);
    int progressive = atoi(argv[4]), marked = atoi(argv[5]);
    enum { width = 37, height = 31, channels = 4 };
    struct jpeg_error_mgr errors;
    struct jpeg_compress_struct c = {0};
    c.err = jpeg_std_error(&errors);
    jpeg_create_compress(&c);
    jpeg_stdio_dest(&c, stdout);
    c.image_width = width;
    c.image_height = height;
    c.input_components = channels;
    c.in_color_space = JCS_CMYK;
    c.data_precision = bits;
    jpeg_set_defaults(&c);
    jpeg_set_colorspace(&c, ycck ? JCS_YCCK : JCS_CMYK);
    jpeg_set_quality(&c, 83, FALSE);
    for (int i = 0; i < channels; ++i) {
        c.comp_info[i].h_samp_factor = c.comp_info[i].v_samp_factor =
            sampled && (i == 0 || (i == 3 && sampled == 1)) ? 2 : 1;
        if (!marked)
            c.comp_info[i].component_id = i + 1;
    }
    c.write_Adobe_marker = marked;
    c.restart_in_rows = 1;
    if (progressive)
        jpeg_simple_progression(&c);
    jpeg_start_compress(&c, TRUE);
    JSAMPLE row8[channels * width];
    J12SAMPLE row12[channels * width];
    while (c.next_scanline < c.image_height) {
        if (bits == 8) {
            JSAMPROW row = row8;
            if (fread(row, sizeof(*row), channels * width, stdin) != channels * width ||
                jpeg_write_scanlines(&c, &row, 1) != 1)
                return 1;
        } else {
            J12SAMPROW row = row12;
            if (fread(row, sizeof(*row), channels * width, stdin) != channels * width ||
                jpeg12_write_scanlines(&c, &row, 1) != 1)
                return 1;
        }
    }
    jpeg_finish_compress(&c);
    jpeg_destroy_compress(&c);
    return 0;
}
