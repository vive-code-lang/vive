// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_NATURAL_HTTP_H
#define VIVE_DEFRADB_NATURAL_HTTP_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <sys/types.h>

enum {
    NATURAL_HTTP_POST = 1,
    NATURAL_HTTP_GET,
    NATURAL_HTTP_PATCH,
    NATURAL_HTTP_DELETE,
    NATURAL_HTTP_COLLECTION_NOT_FOUND,
    NATURAL_HTTP_COLLECTION_LOOKUP,
    NATURAL_HTTP_COLLECTION_LOOKUP_EMPTY,
    NATURAL_HTTP_COLLECTION_REGISTER,
    NATURAL_HTTP_GRAPHQL,
    NATURAL_HTTP_BAD_INACTIVE = 32,
    NATURAL_HTTP_HEAD_MAX = 8192,
    NATURAL_HTTP_BODY_MAX = 4096,
    NATURAL_HTTP_REQUEST_MAX = NATURAL_HTTP_HEAD_MAX + NATURAL_HTTP_BODY_MAX
};

struct natural_http_request {
    uint64_t method;
    union { uint64_t doc_at, version_id_at; };
    union { uint64_t doc_len, version_id_len; };
    uint64_t body_at, body_len;
};

// A positive selector offset distinguishes a supplied empty name from an unfiltered lookup.
struct natural_http_stock_request {
    struct natural_http_request request;
    uint64_t show_deleted, selector_at, selector_len;
};

// The catalog route borrows encoded selector spans from the request line.
struct natural_http_dynamic_request {
    struct natural_http_request request;
    union { uint64_t show_deleted, get_inactive; };
    uint64_t selector_at, selector_len;
    union { uint64_t collection_at, collection_id_at; };
    union { uint64_t collection_len, collection_id_len; };
};

bool vive_natural_http_request(const uint8_t *wire, size_t wire_len,
                               const uint8_t *collection, size_t collection_len,
                               uint64_t *method, uint64_t *doc_at, uint64_t *doc_len,
                               uint64_t *body_at, uint64_t *body_len);
bool vive_natural_http_stock_request(const uint8_t *wire, size_t wire_len,
                                     const uint8_t *collection, size_t collection_len,
                                     uint64_t *method, uint64_t *doc_at, uint64_t *doc_len,
                                     uint64_t *body_at, uint64_t *body_len, uint64_t *show_deleted,
                                     uint64_t *selector_at, uint64_t *selector_len);
bool vive_natural_http_dynamic_request(const uint8_t *wire, size_t wire_len,
                                       uint64_t *method, uint64_t *doc_at, uint64_t *doc_len,
                                       uint64_t *body_at, uint64_t *body_len, uint64_t *show_deleted,
                                       uint64_t *selector_at, uint64_t *selector_len,
                                       uint64_t *collection_at, uint64_t *collection_len);
bool vive_natural_http_query_name(const uint8_t *encoded, size_t encoded_len,
                                  uint8_t *out, size_t capacity, uint64_t *written);
bool vive_natural_http_query_quote(const uint8_t *text, size_t text_len,
                                   uint8_t *out, size_t out_cap, uint64_t at, uint64_t *next);
bool vive_natural_http_response_header(uint64_t status, uint64_t entity_length,
                                       uint8_t *wire, size_t wire_cap, uint64_t *written);
bool vive_natural_http_response(uint64_t status, const uint8_t *body, size_t body_len,
                                uint8_t *wire, size_t wire_cap, uint64_t *written);

int natural_http_listen(uint16_t port, uint16_t *bound_port);
int natural_http_accept(int listener);
ssize_t natural_http_receive(int client, const uint8_t *collection, size_t collection_len,
                             uint8_t *wire, size_t wire_cap, struct natural_http_request *request,
                             int timeout_ms);
ssize_t natural_http_receive_stock(int client, const uint8_t *collection, size_t collection_len,
                                   uint8_t *wire, size_t wire_cap,
                                   struct natural_http_stock_request *request, int timeout_ms);
ssize_t natural_http_receive_dynamic(int client, uint8_t *wire, size_t wire_cap,
                                     struct natural_http_dynamic_request *request, int timeout_ms);
int natural_http_send(int client, const uint8_t *wire, size_t wire_len, int timeout_ms);

#endif
