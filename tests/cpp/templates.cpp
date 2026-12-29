//@ returns y < x ? y : x
template<typename T> T minof(T x,T y){ return y<x ? y : x; }
template<class T> struct R { T value; 
//@ returns this->value
T get()const{return value;}
};
//@ returns x & 7u
template<unsigned K> unsigned keep(unsigned x){return x & K;}
//@ returns (y<x?y:x)+(x&7u)
unsigned pick(unsigned x,unsigned y) { return minof(x,y)+keep<7u>(x); }
//@ returns r.value
unsigned borrow(const R<unsigned>& r) {return r.get();}
