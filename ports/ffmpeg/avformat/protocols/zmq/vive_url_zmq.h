/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_URL_ZMQ_H
#define VIVE_URL_ZMQ_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_url_zmq_scheme(const uint8_t *,size_t,uint64_t *);
bool vive_url_zmq_open(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_url_zmq_close(uint64_t);
bool vive_url_zmq_io(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool ff_vive_zmq_create(uint64_t,uint64_t);
bool ff_vive_zmq_attach(uint64_t,uint64_t,uint64_t);
bool ff_vive_zmq_release(uint64_t,uint64_t);
bool ff_vive_zmq_setup(uint64_t);
bool ff_vive_zmq_interrupt(uint64_t,uint64_t *);
bool ff_vive_zmq_poll(uint64_t,uint64_t,uint64_t *,uint64_t *);
bool ff_vive_zmq_now(uint64_t,uint64_t *);
bool ff_vive_zmq_transfer(uint64_t,uint64_t,uint64_t *);
bool ff_vive_zmq_warn(uint64_t,uint64_t);
bool ff_vive_zmq_overflow(uint64_t,uint64_t);
#endif
