/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_COLOR_LUT_H
#define VIVE_SWSCALE_COLOR_LUT_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_sws_lut_apply(const uint8_t *input, size_t ninput,
                        const uint8_t *tone, size_t ntone,
                        const uint8_t *output, size_t noutput,
                        const uint8_t *src, size_t nsrc, uint8_t *dst, size_t ndst,
                        uint64_t first, uint64_t stride, uint64_t to, uint64_t pitch,
                        uint64_t width, uint64_t rows, uint64_t bits, uint64_t tbits,
                        uint64_t ibits, uint64_t cbits, uint64_t big);
bool vive_sws_cms_curve(uint8_t *curve, size_t len, uint64_t intent, uint64_t lo, uint64_t hi,
                        uint64_t mean, uint64_t black, uint64_t white, uint64_t big);
bool vive_sws_cms_tone_table(const uint8_t *curve, size_t ncurve, uint8_t *output, size_t noutput,
                             uint64_t intent, uint64_t lo, uint64_t hi, uint64_t black,
                             uint64_t white, uint64_t big);
bool vive_sws_cms_jobs(uint64_t size, uint64_t workers, uint64_t *grain, uint64_t *jobs);
bool vive_sws_cms_partition(uint64_t job, uint64_t jobs, uint64_t size, uint64_t slice_size, uint64_t pt,
                            uint64_t *first, uint64_t *end, uint64_t *start, uint64_t *stop);
bool vive_sws_cms_slice(const uint8_t *pq, size_t npq, const uint8_t *model, size_t nmodel,
                        const uint8_t *curve, size_t ncurve, const uint8_t *bounds, size_t nbounds,
                        uint8_t *input, size_t ninput, uint8_t *output, size_t noutput,
                        uint64_t host, uint64_t intent, uint64_t dynamic, uint64_t size,
                        uint64_t ni, uint64_t nc, uint64_t first, uint64_t start, uint64_t big);
bool ff_vive_cms_transfer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *);
bool vive_sws_cms_luminance(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *,
                            uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_sws_lut_route(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_cms_match(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t *);
#endif
