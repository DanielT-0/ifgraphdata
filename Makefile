all: Makefile.rocq
	$(MAKE) -f Makefile.rocq

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

clean:
	if [ -f Makefile.rocq ]; then $(MAKE) -f Makefile.rocq cleanall; fi
	rm -f Makefile.rocq Makefile.rocq.conf .Makefile.rocq.d

.PHONY: all clean
