/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_GNUTLS_H
#define FFMPEG_VIVE_URL_GNUTLS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_url_gnutls_open(uint64_t, uint64_t *);
bool vive_url_gnutls_handshake(uint64_t, uint64_t *);
bool vive_url_gnutls_io(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_gnutls_callback(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_url_gnutls_materials(uint64_t, uint64_t, uint64_t *);
bool vive_tls_fingerprint(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_gnu_error(uint64_t kind, uint64_t *rc);
bool ff_vive_gnu_material_read(uint64_t ref, uint64_t kind, uint64_t *rc);
bool ff_vive_gnu_new_item(uint64_t ref, uint64_t cert, uint64_t *rc);
bool ff_vive_gnu_parse(uint64_t ref, uint64_t cert, uint64_t *rc);
bool ff_vive_gnu_export(uint64_t ref, uint64_t cert, uint64_t *rc);
bool ff_vive_gnu_private_generate(uint64_t ref, uint64_t *rc);
bool ff_vive_gnu_certificate_step(uint64_t ref, uint64_t step, uint64_t *rc);
bool ff_vive_gnu_fingerprint(uint64_t ref, uint64_t *rc);
bool ff_vive_gnu_material_log(uint64_t ref, uint64_t event, uint64_t status);
bool ff_vive_gnu_material_release(uint64_t ref);
bool ff_vive_gnu_global_init(uint64_t ref);
bool ff_vive_gnu_socket_open(uint64_t ref, uint64_t *rc);
bool ff_vive_gnu_options(uint64_t ref, uint64_t *external, uint64_t *datagram, uint64_t *listen,
                         uint64_t *numeric, uint64_t *verify, uint64_t *ca, uint64_t *files,
                         uint64_t *buffers, uint64_t *srtp, uint64_t *mtu);
bool ff_vive_gnu_start(uint64_t ref, uint64_t listen, uint64_t datagram, uint64_t *rc);
bool ff_vive_gnu_sni_name(uint64_t ref, uint64_t *present);
bool ff_vive_gnu_sni(uint64_t ref);
bool ff_vive_gnu_credentials_alloc(uint64_t ref, uint64_t *rc);
bool ff_vive_gnu_trust_store(uint64_t ref, uint64_t file, uint64_t *rc);
bool ff_vive_gnu_verify_flags(uint64_t ref, uint64_t verify);
bool ff_vive_gnu_identity(uint64_t ref, uint64_t kind, uint64_t *rc);
bool ff_vive_gnu_release(uint64_t ref);
bool ff_vive_gnu_class(uint64_t code, uint64_t *kind);
bool ff_vive_gnu_transport_error(uint64_t ref, uint64_t *rc);
bool ff_vive_gnu_notice(uint64_t ref, uint64_t event, uint64_t status);
bool ff_vive_gnu_transport(uint64_t ref, uint64_t datagram, uint64_t mtu);
bool ff_vive_gnu_srtp_profile(uint64_t ref, uint64_t *rc);
bool ff_vive_gnu_blocking(uint64_t ref, uint64_t handshake);
bool ff_vive_gnu_interrupt(uint64_t ref, uint64_t *stop);
bool ff_vive_gnu_handshake(uint64_t ref, uint64_t *rc, uint64_t *fatal);
bool ff_vive_gnu_shutdown_ready(uint64_t ref);
bool ff_vive_gnu_verify(uint64_t ref, uint64_t *rc, uint64_t *invalid);
bool ff_vive_gnu_x509(uint64_t ref, uint64_t *supported);
bool ff_vive_gnu_check_name(uint64_t ref, uint64_t *valid);
bool ff_vive_gnu_mtu(uint64_t ref, uint64_t *size);
bool ff_vive_gnu_record(uint64_t ref, uint64_t writing, uint64_t size, uint64_t *rc);
#endif
