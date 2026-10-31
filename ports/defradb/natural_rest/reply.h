// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_NATURAL_REST_REPLY_H
#define VIVE_NATURAL_REST_REPLY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum rest_reject_kind { REST_BAD_JSON = 1, REST_NO_COLLECTION, REST_BAD_REQUEST, REST_INTERNAL };
enum { REST_MUTATION_WORK = 1463, REST_MUTATION_ENTITY = 192 };
// Binding and command include the one-byte frame length. Acknowledgement and
// prior view start with the two-byte reason. Prior can be empty for POST.
bool vive_rest_mutation_reply(uint64_t method, const uint8_t *bind, size_t bind_size,
    const uint8_t *command, size_t command_size, const uint8_t *ack, size_t ack_size,
    const uint8_t *prior, size_t prior_size, const uint8_t *doc, size_t doc_size,
    uint8_t *work, size_t work_size, uint8_t *output, size_t capacity,
    uint64_t *status, uint64_t *written);

bool vive_rest_create_conflict(uint64_t reason, const uint8_t *doc, size_t doc_len,
    uint8_t *output, size_t capacity, uint64_t *status, uint64_t *written);
bool vive_rest_batch_ids(const uint8_t *ids, size_t ids_len, uint8_t *output, size_t capacity,
    uint64_t *written);

bool vive_rest_reject(uint64_t kind, const uint8_t *body, size_t body_size,
    uint8_t *output, size_t capacity, uint64_t *status, uint64_t *written);
bool vive_rest_scalar_error(uint64_t expected, uint64_t actual,
                            const uint8_t *detail, size_t detail_len,
                            uint8_t *work, size_t work_cap,
                            uint8_t *output, size_t capacity, uint64_t *written);
#endif
