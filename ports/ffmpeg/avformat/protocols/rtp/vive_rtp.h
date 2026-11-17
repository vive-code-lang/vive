/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_RTP_H
#define FFMPEG_VIVE_RTP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_srtp_set_crypto(uint64_t x0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint8_t *p5, size_t n5, uint64_t x6, uint64_t *result);
bool vive_srtp_output_size(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_srtp_seal(uint64_t x0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result);
bool vive_srtp_open_packet(uint64_t x0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result);
bool ff_vive_srtp_release(uint64_t);
bool ff_vive_srtp_report(uint64_t, uint64_t);
bool ff_vive_srtp_tags(uint64_t, uint64_t, uint64_t);
bool ff_vive_srtp_decode_key(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_srtp_start_key(uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_srtp_block(uint64_t, const uint8_t *, size_t, uint8_t *, size_t);
bool ff_vive_srtp_save_key(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_srtp_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_srtp_control(uint64_t, uint64_t);
bool ff_vive_srtp_media(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_srtp_packet_key(uint64_t, uint64_t, uint8_t *, size_t);
bool ff_vive_srtp_authenticate(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_srtp_auth_more(uint64_t, const uint8_t *, size_t);
bool ff_vive_srtp_auth_tag(uint64_t, uint8_t *, size_t);
bool ff_vive_srtp_length(uint64_t, uint64_t);
bool vive_url_rtp_udp_query(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, const uint8_t *p8, size_t n8, const uint8_t *p9, size_t n9, const uint8_t *p10, size_t n10);
bool vive_url_rtp_set_remote(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2);
bool vive_url_rtp_fec(uint64_t x0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_url_rtp_close(uint64_t x0);
bool vive_url_rtp_open(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_url_rtp_read(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result);
bool vive_url_rtp_write(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool ff_vive_rtp_remote_option(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rtp_retarget(uint64_t, uint64_t, uint64_t);
bool ff_vive_rtp_fec_token(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_rtp_notice(uint64_t, uint64_t);
bool ff_vive_rtp_fec_dictionary(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtp_fec_ttl(uint64_t);
bool ff_vive_rtp_clear_filters(uint64_t);
bool ff_vive_rtp_close_child(uint64_t, uint64_t);
bool ff_vive_rtp_get_port(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtp_save_port(uint64_t, uint64_t, uint64_t);
bool ff_vive_rtp_apply_query(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtp_parameters(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_rtp_filter(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtp_timeout(uint64_t, uint64_t);
bool ff_vive_rtp_prepare_fec(uint64_t, uint64_t *);
bool ff_vive_rtp_open_child(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtp_bound_port(uint64_t, uint64_t *);
bool ff_vive_rtp_handles(uint64_t);
bool ff_vive_rtp_free_options(uint64_t);
bool ff_vive_rtp_interrupted(uint64_t, uint64_t *);
bool ff_vive_rtp_poll(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rtp_receive(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtp_filtered(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtp_peer_mask(uint64_t, uint64_t *);
bool ff_vive_rtp_wait_write(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtp_sendto(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtp_write_child(uint64_t, uint64_t, uint64_t *);
bool vive_url_srtp_close(uint64_t x0);
bool vive_url_srtp_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_url_srtp_read(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_url_srtp_write(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool ff_vive_secure_release(uint64_t, uint64_t);
bool ff_vive_secure_close(uint64_t);
bool ff_vive_secure_configure(uint64_t, uint64_t, uint64_t *);
bool ff_vive_secure_open(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_secure_finish(uint64_t, uint64_t);
bool ff_vive_secure_read(uint64_t, uint64_t *);
bool ff_vive_secure_recover(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_secure_write(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_secure_protect(uint64_t, uint64_t, uint64_t *);
#endif
