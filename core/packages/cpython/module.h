// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Compile once as C beside the generated package workers.
#include <Python.h>
#include <structmember.h>
#include "package.h"
#include "vive_core.h"

static inline uint64_t handle(PyObject *object) {
    return (uintptr_t)object;
}

// A checked export can refuse without setting a Python exception.
static int refused(void) {
    if (!PyErr_Occurred())
        PyErr_SetString(PyExc_RuntimeError, "Vive call refused");
    return -1;
}

#define VV_PY_FUNCTION(name, tag, label, doc) \
    static PyObject *method_##name(PyObject *self, PyObject *args, PyObject *kw) { \
        uint64_t result; \
        if (vive_##name(handle(self), handle(args), handle(kw), &result)) \
            return (PyObject *)(uintptr_t)result; \
        refused(); \
        return NULL; \
    }
#define VV_PY_DESCRIPTOR(name, tag, label, doc) \
    {label, (PyCFunction)(void (*)(void))method_##name, METH_VARARGS | METH_KEYWORDS, doc},

#ifdef VIVE_CODES_PY_TYPES
typedef bool (*initialize)(vv_slot_state *, uint64_t, uint64_t, uint64_t);
typedef bool (*cleanup)(vv_slot_state *);
typedef struct { const char *name; cleanup close; } family;
#define VV_PY_COUNT(key, tag, label, doc, init_doc) +1
enum { family_count = 0 VIVE_CODES_PY_TYPES(VV_PY_COUNT) };

// Per-class native layout. CPython 3.12 reserves this data in the metaclass.
typedef struct {
    const family *bases[family_count + 1];
} layout;

typedef struct {
    vv_slot_state state;
    const family *base;
    enum { empty, busy, ready } phase;
} store;

typedef struct {
    PyObject_HEAD
    PyObject *weakrefs;
    store first;
    store *rest;
} instance;

static store *find_store(instance *object, const family *base) {
    if (object->first.base == base) return &object->first;
    for (store *s = object->rest; s && s->base; s++)
        if (s->base == base) return s;
    return NULL;
}

static void clear(store *object, PyTypeObject *owner) {
    PyObject *type, *value, *trace;
    // Resident finalizers can call Python. Preserve the original exception.
    PyErr_Fetch(&type, &value, &trace);
    object->phase = busy;
    if (!object->state.failed && !object->base->close(&object->state)) {
        refused();
        PyErr_WriteUnraisable((PyObject *)owner);
    }
    vv_slot_state_dispose(&object->state);
    object->phase = empty;
    PyErr_Restore(type, value, trace);
}

static int construct(PyObject *self, PyObject *args, PyObject *kw,
                     initialize init, const family *base) {
    store *object = find_store((instance *)self, base);
    if (!object) return refused();
    // Reinitialization must not replace a live store, even from a callback.
    if (object->phase == ready) return 0;
    if (object->phase == busy) return refused();
    object->phase = busy;
    if (init(&object->state, handle(self), handle(args), handle(kw))) {
        object->phase = ready;
        return 0;
    }
    clear(object, Py_TYPE(self));
    return refused();
}

static const family *method_family(PyCFunctionWithKeywords);
static PyObject *allocate(PyTypeObject *, PyObject *, PyObject *);

#define VV_EACH_STORE(self, s) \
    for (store *s = &(self)->first; s && s->base; s = s == &(self)->first ? (self)->rest : s + 1)

static void destroy(PyObject *self) {
    instance *object = (instance *)self;
    PyTypeObject *type = Py_TYPE(self);
    VV_EACH_STORE(object, s)
        if (s->phase == ready) clear(s, type);
    PyMem_Free(object->rest);
    // CPython weak references cannot revive an instance with zero references.
    if (object->weakrefs) PyObject_ClearWeakRefs(self);
    type->tp_free(self);
    Py_DECREF(type);
}

#define VV_PY_METHOD(name, tag, label, doc) \
    static PyObject *method_##name(PyObject *self, PyObject *args, PyObject *kw) { \
        store *object = find_store((instance *)self, method_family(method_##name)); \
        uint64_t result; \
        if (object && object->phase == ready && \
            vive_##name(&object->state, handle(self), handle(args), handle(kw), &result)) \
            return (PyObject *)(uintptr_t)result; \
        refused(); \
        return NULL; \
    }
static PyMemberDef offsets[] = {
    {"__weaklistoffset__", T_PYSSIZET, offsetof(instance, weakrefs), READONLY, NULL}, {0}
};

static int publish_type(PyObject *base, PyObject *module, const char *label,
                        PyType_Spec *spec, PyMethodDef *methods, const family *info) {
    PyObject *type = PyType_FromMetaclass(Py_TYPE(base), module, spec, base);
    if (!type) return -1;
    layout *decl = PyObject_GetTypeData(type, Py_TYPE(base));
    decl->bases[0] = info;
    // Installing the descriptor through the type populates its special method slot.
    for (PyMethodDef *m = methods; m->ml_name; ++m) {
        PyObject *desc = PyDescr_NewMethod((PyTypeObject *)type, m);
        if (!desc || PyObject_SetAttrString(type, m->ml_name, desc) < 0) {
            Py_XDECREF(desc);
            Py_DECREF(type);
            return -1;
        }
        Py_DECREF(desc);
    }
    int status = PyModule_AddObjectRef(module, label, type);
    Py_DECREF(type);
    return status;
}

#define VV_PY_PATH(name, tag, path, doc) path
#define VV_PY_TYPE(key, tag, label, doc, init_doc) \
    static const family info_##key = {VIVE_CODES_PY_MODULE(VV_PY_PATH) "." label, vive_##key##_clear}; \
    VIVE_CODES_##key##_METHODS(VV_PY_METHOD) \
    static PyObject *method_##key##_init(PyObject *self, PyObject *args, PyObject *kw) { \
        if (construct(self, args, kw, vive_##key##_init, &info_##key) < 0) return NULL; \
        Py_RETURN_NONE; \
    } \
    static PyMethodDef methods_##key[] = { \
        VV_PY_DESCRIPTOR(key##_init, 0, "__init__", init_doc) \
        VIVE_CODES_##key##_METHODS(VV_PY_DESCRIPTOR) {0}}; \
    static PyType_Slot slots_##key[] = { \
        {Py_tp_new, allocate}, {Py_tp_dealloc, destroy}, \
        {Py_tp_doc, sizeof(doc) > 1 ? doc : NULL}, {0, NULL} \
    }; \
    static PyType_Spec spec_##key = {VIVE_CODES_PY_MODULE(VV_PY_PATH) "." label, \
        0, 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, slots_##key};

VIVE_CODES_PY_TYPES(VV_PY_TYPE)

// Every method has a statically known family. The compiler can fold this
// constant argument without runtime dictionary or type lookups.
#define VV_PY_MATCH(name, tag, label, doc) if (call == method_##name) return base;
#define VV_PY_FAMILY(key, tag, label, doc, init_doc) \
    { const family *base = &info_##key; VIVE_CODES_##key##_METHODS(VV_PY_MATCH) }

static const family *method_family(PyCFunctionWithKeywords call) {
    VIVE_CODES_PY_TYPES(VV_PY_FAMILY)
    return NULL;
}

// The immutable storage base fixes its metaclass, which owns the extra
// class data. An unrelated class can share the metaclass without this layout.
static PyTypeObject *metaclass(PyTypeObject *type) {
    for (PyTypeObject *t = type; t; t = t->tp_base)
        if (t->tp_dealloc == destroy && (t->tp_flags & Py_TPFLAGS_IMMUTABLETYPE))
            return Py_TYPE(t);
    return NULL;
}

static void include_family(layout *dst, const family *base) {
    const family **p = dst->bases;
    while (*p && *p != base) p++;
    *p = base;
}

// Shared ancestors in an inheritance diamond need one visit, irrespective
// of any Python equality or hashing methods on their metaclasses.
static int collect_bases(PyObject *queue, PyTypeObject *type) {
    PyObject *bases = Py_NewRef(type->tp_bases);
    int result = 0;
    for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(bases); i++) {
        PyObject *base = PyTuple_GET_ITEM(bases, i);
        Py_ssize_t j = 0, end = PyList_GET_SIZE(queue);
        while (j < end && PyList_GET_ITEM(queue, j) != base) j++;
        if (j == end && (result = PyList_Append(queue, base)) < 0) break;
    }
    Py_DECREF(bases);
    return result;
}

// Visit bases breadth-first, reusing materialized parent layouts.
static layout *class_layout(PyTypeObject *type, PyTypeObject *meta) {
    layout *dst = PyObject_GetTypeData((PyObject *)type, meta);
    if (dst->bases[0]) return dst;
    layout found = {0};
    PyObject *queue = PyList_New(0);
    if (!queue) return NULL;
    if (PyList_Append(queue, (PyObject *)type) < 0) { Py_DECREF(queue); return NULL; }
    for (Py_ssize_t i = 0; i < PyList_GET_SIZE(queue); i++) {
        PyObject *item = PyList_GET_ITEM(queue, i);
        if (!PyObject_TypeCheck(item, meta)) continue;
        PyTypeObject *parent = (PyTypeObject *)item;
        layout *prior = PyObject_GetTypeData(item, meta);
        if (prior->bases[0]) {
            for (unsigned j = 0; prior->bases[j]; j++) include_family(&found, prior->bases[j]);
            continue;
        }
        if (collect_bases(queue, parent) < 0) {
            Py_DECREF(queue);
            return NULL;
        }
    }
    Py_DECREF(queue);
    *dst = found;
    return dst;
}

static PyObject *allocate(PyTypeObject *type, PyObject *args, PyObject *kw) {
    PyTypeObject *meta = metaclass(type);
    if (!meta || !PyObject_TypeCheck((PyObject *)type, meta)) { refused(); return NULL; }
    layout *order = class_layout(type, meta);
    if (!order) return NULL;
    store *rest = NULL;
    if (order->bases[1]) {
        size_t n = 2;
        while (order->bases[n]) n++;
        rest = PyMem_Calloc(n, sizeof(*rest));
        if (!rest) return PyErr_NoMemory();
        for (size_t i = 1; i < n; i++) rest[i - 1].base = order->bases[i];
    }
    instance *object = (instance *)PyType_GenericNew(type, args, kw);
    if (!object) { PyMem_Free(rest); return NULL; }
    object->first.base = order->bases[0];
    object->rest = rest;
    return (PyObject *)object;
}

// A public type may have been renamed since registration.
static const char *family_name(PyTypeObject *type, const family *missing) {
    PyTypeObject *meta = metaclass(type);
    if (!meta) return missing->name;
    for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(type->tp_mro); i++) {
        PyObject *base = PyTuple_GET_ITEM(type->tp_mro, i);
        PyTypeObject *parent = (PyTypeObject *)base;
        if (parent->tp_dealloc != destroy || !PyObject_TypeCheck(base, meta)) continue;
        layout *decl = PyObject_GetTypeData(base, meta);
        if (decl->bases[0] == missing) return parent->tp_name;
    }
    return missing->name;
}

static PyObject *call_type(PyObject *cls, PyObject *args, PyObject *kw) {
    PyObject *object = PyType_Type.tp_call(cls, args, kw);
    if (!object || !PyObject_TypeCheck(object, (PyTypeObject *)cls)) return object;
    if (Py_TYPE(object)->tp_dealloc != destroy && !metaclass(Py_TYPE(object))) return object;
    instance *value = (instance *)object;
    VV_EACH_STORE(value, s) {
        if (s->phase != ready) {
            PyErr_Format(PyExc_TypeError, "%s.__init__() must be called when overriding __init__",
                         family_name(Py_TYPE(object), s->base));
            Py_DECREF(object);
            return NULL;
        }
    }
    return object;
}

#define VV_PY_ADD_TYPE(key, tag, label, doc, init_doc) \
    if (publish_type(base, module, label, &spec_##key, methods_##key, &info_##key) < 0) { \
        Py_DECREF(base); \
        return -1; \
    }

static int publish_types(PyObject *module) {
    PyType_Slot slots[] = {{Py_tp_call, call_type}, {0, NULL}};
    PyType_Spec spec = {VIVE_CODES_PY_MODULE(VV_PY_PATH) ".Type", -(int)sizeof(layout), 0,
                        Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, slots};
    PyObject *meta = PyType_FromSpecWithBases(&spec, (PyObject *)&PyType_Type);
    if (!meta) return -1;
    PyType_Slot shared[] = {{Py_tp_new, allocate}, {Py_tp_dealloc, destroy},
                            {Py_tp_members, offsets}, {0, NULL}};
    PyType_Spec shape = {VIVE_CODES_PY_MODULE(VV_PY_PATH) ".Instance", sizeof(instance), 0,
                         Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE | Py_TPFLAGS_IMMUTABLETYPE, shared};
    PyObject *base = PyType_FromMetaclass((PyTypeObject *)meta, module, &shape, NULL);
    Py_DECREF(meta);
    if (!base) return -1;
    VIVE_CODES_PY_TYPES(VV_PY_ADD_TYPE)
    Py_DECREF(base);
    return 0;
}
#else
static int publish_types(PyObject *module) { (void)module; return 0; }
#endif

#ifndef VIVE_CODES_PY_FUNCTIONS
#define VIVE_CODES_PY_FUNCTIONS(ROW)
#endif
VIVE_CODES_PY_FUNCTIONS(VV_PY_FUNCTION)
static PyMethodDef functions[] = {VIVE_CODES_PY_FUNCTIONS(VV_PY_DESCRIPTOR) {0}};
#define VV_PY_MODULE(name, tag, path, doc) \
    static int run(PyObject *module) { \
        if (publish_types(module) < 0) return -1; \
        return vive_##name##_exec(handle(module)) ? 0 : refused(); \
    } \
    static PyModuleDef_Slot slots[] = {{Py_mod_exec, run}, {0, NULL}}; \
    static struct PyModuleDef spec = {PyModuleDef_HEAD_INIT, path, sizeof(doc) > 1 ? doc : NULL, 0, functions, slots, NULL, NULL, NULL}; \
    PyMODINIT_FUNC PyInit_##name(void) { return PyModuleDef_Init(&spec); }

VIVE_CODES_PY_MODULE(VV_PY_MODULE)
