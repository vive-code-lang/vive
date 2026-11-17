/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_URL_MBEDTLS_H
#define VIVE_URL_MBEDTLS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_url_mbed_handshake(uint64_t, uint64_t *);
bool vive_url_mbed_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_mbed_close(uint64_t, uint64_t);
bool vive_url_mbed_export(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_mbed_io(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_mbed_transport(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_mbed_secret(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                          uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_url_mbed_key(uint64_t, uint64_t *);
bool vive_url_mbed_certificate(uint64_t, uint64_t *);
bool vive_url_mbed_generate(uint64_t, uint64_t *);
bool vive_url_mbed_load(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_mbed_copy_pem(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_url_mbed_fingerprint(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_mbed_settings(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mbed_configure(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mbed_release(uint64_t, uint64_t);
bool ff_vive_mbed_derive(uint64_t, uint64_t *);
bool ff_vive_mbed_export_notice(uint64_t, uint64_t);
bool ff_vive_mbed_handshake_once(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mbed_blocking(uint64_t, uint64_t);
bool ff_vive_mbed_failure(uint64_t, uint64_t, uint64_t);
bool ff_vive_mbed_read_closed(uint64_t);
bool ff_vive_mbed_transfer(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mbed_peer_address(uint64_t, uint64_t *);
bool ff_vive_mbed_io_notice(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mbed_callback_notice(uint64_t, uint64_t, uint64_t);
bool ff_vive_mbed_key_action(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mbed_cert_action(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mbed_pem_read(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mbed_material_action(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mbed_material_error(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
