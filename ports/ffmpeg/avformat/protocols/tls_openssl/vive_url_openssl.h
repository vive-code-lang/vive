/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_OPENSSL_H
#define FFMPEG_VIVE_URL_OPENSSL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_url_ossl_bio_io(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_ossl_bio_ctrl(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_ossl_io(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_ossl_handshake(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_ossl_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_ossl_close(uint64_t);
bool vive_url_ossl_bio_result(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ossl_status(uint64_t ref, uint64_t result, uint64_t *retry, uint64_t *ended);
bool ff_vive_ossl_next_error(uint64_t ref, uint64_t *code);
bool ff_vive_ossl_report_error(uint64_t ref, uint64_t kind, uint64_t code);
bool ff_vive_ossl_take_io_error(uint64_t ref, uint64_t *code);
bool ff_vive_ossl_record_io_error(uint64_t ref, uint64_t code);
bool ff_vive_ossl_retry_flag(uint64_t ref, uint64_t flag);
bool ff_vive_ossl_socket_io(uint64_t ref, uint64_t write, uint64_t size, uint64_t *result);
bool ff_vive_ossl_use_peer(uint64_t ref, uint64_t *result);
bool ff_vive_ossl_nonblock(uint64_t ref, uint64_t value);
bool ff_vive_ossl_secure_io(uint64_t ref, uint64_t write, uint64_t size, uint64_t *result);
bool ff_vive_ossl_data_mtu(uint64_t ref, uint64_t *size);
bool ff_vive_ossl_handshake_step(uint64_t ref, uint64_t *result);
bool ff_vive_ossl_handshake_done(uint64_t ref, uint64_t *finished);
bool ff_vive_ossl_release_mask(uint64_t ref, uint64_t *session, uint64_t *ctx, uint64_t *owned, uint64_t *method);
bool ff_vive_ossl_release_part(uint64_t ref, uint64_t part);
bool ff_vive_ossl_options(uint64_t ref, uint64_t *listen, uint64_t *verify, uint64_t *named,
                          uint64_t *srtp, uint64_t *external, uint64_t *mtu);
bool ff_vive_ossl_datagram(uint64_t ref);
bool ff_vive_ossl_transport(uint64_t ref, uint64_t *result);
bool ff_vive_ossl_context(uint64_t ref, uint64_t datagram, uint64_t listen);
bool ff_vive_ossl_min_version(uint64_t ref);
bool ff_vive_ossl_sources(uint64_t ref, uint64_t *ca, uint64_t *cert_file, uint64_t *key_file,
                          uint64_t *cert_data, uint64_t *key_data);
bool ff_vive_ossl_ca(uint64_t ref, uint64_t named);
bool ff_vive_ossl_credential(uint64_t ref, uint64_t key, uint64_t source);
bool ff_vive_ossl_generate(uint64_t ref, uint64_t cert, uint64_t *status);
bool ff_vive_ossl_verify(uint64_t ref);
bool ff_vive_ossl_srtp(uint64_t ref);
bool ff_vive_ossl_session(uint64_t ref);
bool ff_vive_ossl_server_name(uint64_t ref, uint64_t mode);
bool ff_vive_ossl_attach_log(uint64_t ref);
bool ff_vive_ossl_attach_bio(uint64_t ref);
bool ff_vive_ossl_set_mtu(uint64_t ref, uint64_t size);
bool ff_vive_ossl_role(uint64_t ref, uint64_t listen);
bool ff_vive_ossl_negotiate(uint64_t ref, uint64_t listen, uint64_t *status);
bool ff_vive_ossl_notice(uint64_t ref, uint64_t kind, uint64_t value);
bool vive_url_ossl_fingerprint_text(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_url_ossl_private_key(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_ossl_certificate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_ossl_make_material(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_ossl_read_material(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ossl_material_read(uint64_t ref, uint64_t field, uint64_t *status);
bool ff_vive_ossl_memory_input(uint64_t ref, uint64_t field);
bool ff_vive_ossl_decode_input(uint64_t ref, uint64_t field);
bool ff_vive_ossl_pem_destination(uint64_t ref, uint64_t field, uint64_t *present, uint64_t *size);
bool ff_vive_ossl_memory_output(uint64_t ref);
bool ff_vive_ossl_write_pem(uint64_t ref, uint64_t field);
bool ff_vive_ossl_copy_pem(uint64_t ref, uint64_t field, uint64_t limit, uint64_t *count);
bool ff_vive_ossl_finish_pem(uint64_t ref, uint64_t field, uint64_t length);
bool ff_vive_ossl_fingerprint(uint64_t ref, uint64_t *status);
bool ff_vive_ossl_key_step(uint64_t ref, uint64_t part);
bool ff_vive_ossl_cert_step(uint64_t ref, uint64_t part, uint64_t value);
bool ff_vive_ossl_material_notice(uint64_t ref, uint64_t kind, uint64_t part);
bool vive_url_ossl_export(uint64_t, uint8_t *, size_t, uint64_t *);
bool vive_url_ossl_event(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ossl_material_export(uint64_t, const uint8_t *, size_t, uint8_t *, size_t);
bool ff_vive_ossl_export_notice(uint64_t);
bool ff_vive_ossl_pem_open(uint64_t, uint64_t);
bool ff_vive_ossl_pem_parse(uint64_t, uint64_t);
bool ff_vive_ossl_pem_close(uint64_t);
#endif
