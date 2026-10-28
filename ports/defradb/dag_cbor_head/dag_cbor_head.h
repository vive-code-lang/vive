#ifndef VIVE_DEFRADB_DAG_CBOR_HEAD_H
#define VIVE_DEFRADB_DAG_CBOR_HEAD_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { VIVE_DAG_CBOR_HEAD_MAX = 9 };

bool vive_dag_cbor_head(uint64_t major, uint64_t value, uint8_t *output,
                        size_t capacity, uint64_t *written);

#endif
