/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Read Clang's definition ranges in one preprocessed FFmpeg translation unit. */
#include <clang-c/Index.h>
#include <stdio.h>
#include <string.h>

struct body {
    CXCursor node;
    unsigned loops, branches, assembly;
    int first;
};

static void print_string(CXString text)
{
    const char *s = clang_getCString(text);
    if (s)
        fputs(s, stdout);
    clang_disposeString(text);
}

static enum CXChildVisitResult inspect(CXCursor c, CXCursor parent, CXClientData data)
{
    struct body *b = data;
    enum CXCursorKind k = clang_getCursorKind(c);
    switch (k) {
    case CXCursor_CompoundStmt:
        if (clang_getCursorKind(parent) == CXCursor_FunctionDecl)
            b->node = c;
        break;
    case CXCursor_ForStmt: case CXCursor_DoStmt: case CXCursor_WhileStmt:
        b->loops++;
        break;
    case CXCursor_IfStmt: case CXCursor_SwitchStmt: case CXCursor_ConditionalOperator:
        b->branches++;
        break;
    case CXCursor_GCCAsmStmt: case CXCursor_MSAsmStmt:
        b->assembly++;
        break;
    case CXCursor_CallExpr: {
        CXCursor target = clang_getCursorReferenced(c);
        if (!b->first)
            putchar(',');
        b->first = 0;
        if (clang_getCursorKind(target) == CXCursor_FunctionDecl)
            print_string(clang_getCursorSpelling(target));
        else
            putchar('*');
        break;
    }
    default: break;
    }
    return CXChildVisit_Recurse;
}

static enum CXChildVisitResult declaration(CXCursor c, CXCursor parent, CXClientData data)
{
    (void)parent;
    int declarations = data != NULL;
    enum CXCursorKind k = clang_getCursorKind(c);
    if (k == CXCursor_LinkageSpec || k == CXCursor_Namespace || k == CXCursor_UnexposedDecl)
        return CXChildVisit_Recurse;
    unsigned defined = clang_isCursorDefinition(c);
    if ((k != CXCursor_FunctionDecl && k != CXCursor_VarDecl) || (!declarations && !defined))
        return CXChildVisit_Continue;
    CXSourceLocation loc = clang_getCursorLocation(c);
    if (clang_Location_isInSystemHeader(loc))
        return CXChildVisit_Continue;
    CXString file;
    unsigned line;
    clang_getPresumedLocation(loc, &file, &line, NULL);
    print_string(file);
    const char *kind = k == CXCursor_FunctionDecl ? (defined ? "function" : "prototype")
                                                  : (defined ? "data" : "extern data");
    printf("\t%u\t%s\t", line, kind);
    print_string(clang_getCursorSpelling(c));
    putchar('\t');
    print_string(clang_getTypeSpelling(clang_getCursorType(c)));
    putchar('\t');
    struct body b = { .node = c, .first = 1 };
    if (k == CXCursor_FunctionDecl && defined)
        clang_visitChildren(c, inspect, &b);
    CXSourceRange range = clang_getCursorExtent(b.node);
    unsigned begin, end;
    clang_getFileLocation(clang_getRangeStart(range), NULL, NULL, NULL, &begin);
    clang_getFileLocation(clang_getRangeEnd(range), NULL, NULL, NULL, &end);
    const char *linkage = clang_getCursorLinkage(c) == CXLinkage_External ? "external" : "internal";
    printf("\t%u\t%u\t%u\t%u\t%u\t%s\n", begin, end, b.loops, b.branches, b.assembly, linkage);
    return CXChildVisit_Continue;
}

int main(int argc, char **argv)
{
    int declarations = argc > 1 && strcmp(argv[1], "--declarations") == 0;
    if (declarations) {
        --argc;
        ++argv;
    }
    if (argc < 2)
        return 2;
    CXIndex index = clang_createIndex(0, 0);
    CXTranslationUnit tu = NULL;
    enum CXErrorCode error = clang_parseTranslationUnit2(index, argv[1],
        (const char *const *)(argv + 2), argc - 2, NULL, 0, CXTranslationUnit_None, &tu);
    if (error != CXError_Success) {
        fprintf(stderr, "libclang could not parse %s (error %d)\n", argv[1], error);
        return 1;
    }
    int failed = 0;
    for (unsigned i = 0; i < clang_getNumDiagnostics(tu); ++i) {
        CXDiagnostic d = clang_getDiagnostic(tu, i);
        if (clang_getDiagnosticSeverity(d) >= CXDiagnostic_Error) {
            CXString message = clang_formatDiagnostic(d, clang_defaultDiagnosticDisplayOptions());
            fprintf(stderr, "%s\n", clang_getCString(message));
            clang_disposeString(message);
            failed = 1;
        }
        clang_disposeDiagnostic(d);
    }
    if (!failed)
        clang_visitChildren(clang_getTranslationUnitCursor(tu), declaration, declarations ? &declarations : NULL);
    clang_disposeTranslationUnit(tu);
    clang_disposeIndex(index);
    return failed;
}
