# Link a provider differential with an independent, configured FFmpeg build.
$(CHECK_OUT): $(CHECK_SOURCE) $(CHECK_LIB) $(CHECK_EXTRA_LIBS) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -I"$(dir $(CHECK_LIB))" $(addprefix -I,$(dir $(CHECK_EXTRA_LIBS))) -c "$(CHECK_SOURCE)" -o "$@.o"
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) "$@.o" "$(CHECK_LIB)" $(CHECK_EXTRA_LIBS) $(FF_EXTRALIBS))
