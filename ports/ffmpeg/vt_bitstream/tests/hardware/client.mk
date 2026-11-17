vt-decode-client: $(VT_SOURCE) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -c "$<" -o "$@.o"
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) "$@.o" $(FF_EXTRALIBS))
