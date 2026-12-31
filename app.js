window.API_CADERNOS='https://script.google.com/macros/s/AKfycbwDWIchczpUlDdHwCVAVdfFFB1MRC6C_09XTx0fdEZwQU2yyCEMftsWPgxGkqLFPxHW/exec';window.LOGIN_CADERNOS='https://script.google.com/macros/s/AKfycbxzYGT-wO7EXStbIY6aEB3KSlAzD-s6CuIWVhNEopVabe_Zk_BIRe_2bfJvlpjpIAMe/exec#atalho';
// Correção de documento fotografado: acha a folha, endireita, tira sombra. Roda no próprio aparelho.
const Scan=(()=>{
const mk=(w,h)=>{const c=document.createElement('canvas');c.width=Math.round(w);c.height=Math.round(h);return c};
const ctx=c=>c.getContext('2d',{willReadFrequently:true});
function shrink(src,max){const w=src.naturalWidth||src.width,h=src.naturalHeight||src.height,k=Math.min(1,max/Math.max(w,h)),c=mk(w*k,h*k),x=ctx(c);x.imageSmoothingQuality='high';x.drawImage(src,0,0,c.width,c.height);return c}
function blur(a,w,h,r){const t=new Float32Array(a.length),o=new Float32Array(a.length);
 const pass=(s,d,n,m,st,ln)=>{for(let j=0;j<m;j++){let z=0;const b=j*ln;for(let i=-r;i<=r;i++)z+=s[b+Math.min(n-1,Math.max(0,i))*st];for(let i=0;i<n;i++){d[b+i*st]=z/(2*r+1);z+=s[b+Math.min(n-1,i+r+1)*st]-s[b+Math.max(0,i-r)*st]}}};
 pass(a,t,w,h,1,w);pass(t,o,h,w,w,1);return o}
function solve(A,b){const n=b.length;for(let i=0;i<n;i++){let p=i;for(let r=i+1;r<n;r++)if(Math.abs(A[r][i])>Math.abs(A[p][i]))p=r;[A[i],A[p]]=[A[p],A[i]];[b[i],b[p]]=[b[p],b[i]];for(let r=i+1;r<n;r++){const f=A[r][i]/A[i][i];for(let c=i;c<n;c++)A[r][c]-=f*A[i][c];b[r]-=f*b[i]}}
 const x=Array(n);for(let i=n-1;i>=0;i--){let s=b[i];for(let c=i+1;c<n;c++)s-=A[i][c]*x[c];x[i]=s/A[i][i]}return x}
// transformação que leva os 4 pontos "de" aos 4 pontos "para"
function homography(from,to){const A=[],b=[];from.forEach(([x,y],i)=>{const[u,v]=to[i];A.push([x,y,1,0,0,0,-u*x,-u*y]);b.push(u);A.push([0,0,0,x,y,1,-v*x,-v*y]);b.push(v)});return[...solve(A,b),1]}
const dist=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]);
const area=q=>Math.abs(q.reduce((s,p,i)=>{const n=q[(i+1)%q.length];return s+p[0]*n[1]-n[0]*p[1]},0))/2;
function hull(P){P.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const cr=(o,a,b)=>(a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0]);const half=L=>{const s=[];for(const p of L){while(s.length>1&&cr(s[s.length-2],s[s.length-1],p)<=0)s.pop();s.push(p)}s.pop();return s};return[...half(P),...half([...P].reverse())]}
function order(q){const cx=q.reduce((s,p)=>s+p[0],0)/4,cy=q.reduce((s,p)=>s+p[1],0)/4;q=[...q].sort((a,b)=>Math.atan2(a[1]-cy,a[0]-cx)-Math.atan2(b[1]-cy,b[0]-cx));let k=0;q.forEach((p,i)=>{if(p[0]+p[1]<q[k][0]+q[k][1])k=i});return[0,1,2,3].map(i=>q[(k+i)%4])}
const inset=q=>{const x=q.reduce((s,p)=>s+p[0],0)/4,y=q.reduce((s,p)=>s+p[1],0)/4;return q.map(p=>[p[0]+(x-p[0])*.016,p[1]+(y-p[1])*.016])};
// região da folha: parte do centro e avança por tons parecidos, sem pular bordas nem mudar de cor
function flood(d,w,h){const N=w*h,ch=[0,1,2].map(e=>{let g=new Float32Array(N);for(let i=0;i<N;i++)g[i]=Math.log(d[i*4+e]+12);
  // fechamento: apaga as letras, deixa o papel
  const mm=(a,r,sg)=>{const pas=(s,st,n,m,ln)=>{const o=new Float32Array(N);for(let j=0;j<m;j++)for(let i=0;i<n;i++){let v=-1e9;for(let k=-r;k<=r;k++){const q=i+k;if(q>=0&&q<n){const z=sg*s[j*ln+q*st];if(z>v)v=z}}o[j*ln+i*st]=sg*v}return o};return pas(pas(a,1,w,h,w),w,h,w,1)};
  return blur(mm(mm(g,4,1),4,-1),w,h,1)});
 let best=null;const seeds=[[.5,.5],[.5,.62],[.42,.42],[.58,.42],[.5,.75]];
 for(const[sx,sy]of seeds){const s0=(sy*h|0)*w+(sx*w|0),M=new Uint8Array(N),q=[s0];M[s0]=1;let n=0;const c0=[ch[0][s0]-ch[1][s0],ch[2][s0]-ch[1][s0]];
  while(q.length){const p=q.pop(),x=p%w,y=p/w|0;n++;for(const[u,v]of[[1,0],[-1,0],[0,1],[0,-1]]){const a=x+u,b=y+v;if(a<0||b<0||a>=w||b>=h)continue;const k=b*w+a;if(M[k])continue;let t=0;for(const g of ch)t=Math.max(t,Math.abs(g[k]-g[p]));if(t>.085)continue;if(Math.abs(ch[0][k]-ch[1][k]-c0[0])>.3||Math.abs(ch[2][k]-ch[1][k]-c0[1])>.34)continue;M[k]=1;q.push(k)}}
  if(!best||n>best.n*1.15)best={M,n}}
 return best}
// acha a folha: retas da foto (e a beirada da foto, quando a folha sai do quadro), conferidas com a região da folha
function detect(src){
 const c=shrink(src,360),w=c.width,h=c.height,d=ctx(c).getImageData(0,0,w,h).data,N=w*h,G=new Float32Array(N),A=new Float32Array(N);
 const ch=[0,1,2].map(e=>{const g=new Float32Array(N);for(let i=0;i<N;i++)g[i]=Math.log(d[i*4+e]+12)*60;return blur(g,w,h,1)});
 for(let y=2;y<h-2;y++)for(let x=2;x<w-2;x++){const i=y*w+x;let m=0,an=0;for(const g of ch){const gx=g[i+1]-g[i-1]+.5*(g[i+1+w]-g[i-1+w]+g[i+1-w]-g[i-1-w]),gy=g[i+w]-g[i-w]+.5*(g[i+w+1]-g[i-w+1]+g[i+w-1]-g[i-w-1]),z=Math.hypot(gx,gy);if(z>m){m=z;an=Math.atan2(gy,gx)}}G[i]=m;A[i]=an}
 const E=new Float32Array(N);for(let y=2;y<h-2;y++)for(let x=2;x<w-2;x++){const i=y*w+x,m=G[i];if(m<3)continue;const ux=Math.round(Math.cos(A[i])),uy=Math.round(Math.sin(A[i]));if(m>=G[i+ux+uy*w]&&m>=G[i-ux-uy*w])E[i]=Math.min(1,m/14)}
 const F=flood(d,w,h),M=F.M;
 const T=360,R=Math.ceil(Math.hypot(w,h)),W2=2*R+1,H=new Float32Array(T*W2),st=Math.PI*2/T;
 // a borda da região da folha também vota, para folhas de beirada curva ou fraca
 for(let y=2;y<h-2;y++)for(let x=2;x<w-2;x++){const i=y*w+x;if(!E[i])continue;const t0=Math.round(A[i]/st);let peso=E[i],pr=0;for(let j=-3;j<=3&&!pr;j+=3)for(let k=-3;k<=3;k+=3){const q=i+j*w+k;if(q>0&&q<N&&M[q]!=M[i]){pr=1;break}}if(pr)peso*=1.6;for(let k=-3;k<=3;k++){const t=((t0+k)%T+T)%T,r=Math.round(x*Math.cos(t*st)+y*Math.sin(t*st))+R;H[t*W2+r]+=peso*(1-Math.abs(k)*.15)}}
 const lines=[];for(let n=0;n<34;n++){let b=0,bi=0;for(let i=0;i<H.length;i++)if(H[i]>b){b=H[i];bi=i}if(b<Math.min(w,h)*.1)break;const t=bi/W2|0,r=bi%W2;lines.push({t:t*st,r:r-R,b});for(let k=-5;k<=5;k++){const q=((t+k)%T+T)%T;for(let j=-4;j<=4;j++)if(r+j>=0&&r+j<W2)H[q*W2+r+j]=0}}
 // beirada da foto entra como lado possível se a folha encosta nela
 const enc=(f,n)=>{let s=0;for(let i=0;i<n;i++)s+=M[f(i)];return s/n};
 const bd=[[0,1,enc(y=>y*w+2,h)],[Math.PI,-(w-1)+.5,enc(y=>y*w+w-3,h)],[Math.PI/2,1,enc(x=>2*w+x,w)],[Math.PI*1.5,-(h-1)+.5,enc(x=>(h-3)*w+x,w)]];
 // região que toca três lados ou mais vazou para a mesa (mesa clara, sombra): não serve de guia, valem só as retas
 const vaza=bd.filter(z=>z[2]>.25).length>2;if(!vaza)bd.forEach(([t,r,e])=>{if(e>.25)lines.push({t,r,e,v:1})});
 const cross=(a,b)=>{const z=Math.cos(a.t)*Math.sin(b.t)-Math.sin(a.t)*Math.cos(b.t);if(Math.abs(z)<.35)return null;return[(a.r*Math.sin(b.t)-b.r*Math.sin(a.t))/z,(Math.cos(a.t)*b.r-Math.cos(b.t)*a.r)/z]};
 const side=(l,p,q,cx,cy)=>{const L=dist(p,q),n=Math.max(8,L/2|0);if(l.v){let s=0;for(let k=0;k<n;k++){const x=Math.min(w-3,Math.max(2,Math.round(p[0]+(q[0]-p[0])*(k+.5)/n))),y=Math.min(h-3,Math.max(2,Math.round(p[1]+(q[1]-p[1])*(k+.5)/n)));s+=M[y*w+x]}return{v:.72*s/n}}
  let nx=(q[1]-p[1])/L,ny=-(q[0]-p[0])/L;if((cx-p[0])*nx+(cy-p[1])*ny<0){nx=-nx;ny=-ny}let s=0;for(let k=0;k<n;k++){const x=p[0]+(q[0]-p[0])*(k+.5)/n,y=p[1]+(q[1]-p[1])*(k+.5)/n;let best=0;for(let j=-4;j<=4;j++){const X=Math.round(x+nx*j),Y=Math.round(y+ny*j);if(X<2||Y<2||X>w-3||Y>h-3)continue;const i=Y*w+X;if(E[i]){const co=Math.cos(A[i])*nx+Math.sin(A[i])*ny,pe=Math.abs(j)>2?.8:1;if(co>.8)best=Math.max(best,(.55+.45*E[i])*pe);else if(co<-.8)best=Math.max(best,.25*pe)}}s+=best}return{v:s/n}};
 const ang=(a,b)=>{let z=Math.abs(a.t-b.t)%(2*Math.PI);return z>Math.PI?2*Math.PI-z:z};
 // quanto a região da folha e o quadrilátero coincidem (em grade)
 const pts=[];for(let y=2;y<h;y+=5)for(let x=2;x<w;x+=5)pts.push([x,y,M[y*w+x]]);const tot=pts.reduce((s,p)=>s+p[2],0)||1;
 const casa=P=>{let i=0,n=0;const sg=Math.sign((P[1][0]-P[0][0])*(P[2][1]-P[1][1])-(P[1][1]-P[0][1])*(P[2][0]-P[1][0]));for(const[x,y,m]of pts){let d=1;for(let k=0;k<4&&d;k++){const a=P[k],b=P[(k+1)%4];if(((b[0]-a[0])*(y-a[1])-(b[1]-a[1])*(x-a[0]))*sg<0)d=0}if(d){n++;i+=m}}return i/(tot+n-i)};
 let top=[],V=lines;
 for(let a=0;a<V.length;a++)for(let b=a+1;b<V.length;b++){if(ang(V[a],V[b])<2.5)continue;for(let e=a+1;e<V.length;e++)for(let f=e+1;f<V.length;f++){if(e==b||f==b||ang(V[e],V[f])<2.5)continue;
  const O=[V[a],V[e],V[b],V[f]];if(O.reduce((s,l)=>s+(l.v||0),0)>2)continue;const P=[cross(O[0],O[1]),cross(O[1],O[2]),cross(O[2],O[3]),cross(O[3],O[0])];if(P.some(p=>!p||p[0]<-w*.05||p[1]<-h*.05||p[0]>w*1.05||p[1]>h*1.05))continue;
  const ar=area(P);if(ar<N*.07)continue;let ok=1;for(let i=0;i<4;i++){const u=P[(i+3)%4],v=P[i],z=P[(i+1)%4],co=((u[0]-v[0])*(z[0]-v[0])+(u[1]-v[1])*(z[1]-v[1]))/(dist(u,v)*dist(z,v));if(Math.abs(co)>.62)ok=0}if(!ok)continue;
  const cx=(P[0][0]+P[1][0]+P[2][0]+P[3][0])/4,cy=(P[0][1]+P[1][1]+P[2][1]+P[3][1])/4,S=P.map((p,i)=>side(O[(i+1)%4],p,P[(i+1)%4],cx,cy).v),mn=Math.min(...S),av=S.reduce((s,x)=>s+x,0)/4;
  top.push({s:(av*.6+mn*.4)*(vaza?.78+.22*Math.min(1,ar/(N*.45)):.85+.15*Math.min(1,ar/(N*.45))),mn,q:P,O})}}
 top.sort((a,b)=>b.s-a.s);top=top.slice(0,160);for(const t of top){t.i=casa(t.q);if(!vaza)t.s=t.s*.62+t.i*.5}top.sort((a,b)=>b.s-a.s);const t=top[0];
 const k=v=>Math.min(1,Math.max(0,v)),nq=P=>P.map(([x,y])=>[k((x+.5)/w),k((y+.5)/h)]);
 if(!t||t.s<.52||t.mn<.16)return{ok:false,s:t&&t.s,q:[[.06,.06],[.94,.06],[.94,.94],[.06,.94]]};
 // folha de cima de um bloco ou de uma pilha: se uma reta atravessa a folha toda perto de um lado e a faixa de fora está vazia, o corte é nela
 let Q=t.q,L=t.O;const ar0=area(Q);
 const forca=(p,q)=>{const Lg=dist(p,q),n=Lg/2|0,nx=(q[1]-p[1])/Lg,ny=-(q[0]-p[0])/Lg;let s=0;for(let i=0;i<n;i++){const x=p[0]+(q[0]-p[0])*(i+.5)/n,y=p[1]+(q[1]-p[1])*(i+.5)/n;let b=0;for(let j=-3;j<=3;j++){const X=Math.round(x+nx*j),Y=Math.round(y+ny*j);if(X<1||Y<1||X>w-2||Y>h-2)continue;const z=Y*w+X;if(E[z]>.2&&Math.abs(Math.cos(A[z])*nx+Math.sin(A[z])*ny)>.8)b=1}s+=b}return s/n};
 for(let vez=0;vez<3;vez++){let mud=0;const I=retas(src,nq(Q));for(let i=0;i<4;i++){let m=null;for(const l of lines){if(l.v||L.includes(l))continue;const o=L[(i+1)%4];let da=Math.abs(l.t-o.t)%Math.PI;da=Math.min(da,Math.PI-da);if(da>.16)continue;
   const a=cross(L[i],l),b=cross(l,L[(i+2)%4]);if(!a||!b)continue;const P=[...Q];P[i]=a;P[(i+1)%4]=b;const v0=dist(Q[i],Q[(i+3)%4]),v1=dist(Q[(i+1)%4],Q[(i+2)%4]),d0=1-dist(a,Q[(i+3)%4])/v0,d1=1-dist(b,Q[(i+2)%4])/v1;if(d0<-.012||d1<-.012||Math.max(d0,d1)<.006||Math.max(d0,d1)>.24)continue;
   const f=forca(a,b);if(f<.7)continue;if(!I.vazia(i,d0,d1))continue;const pt=f+Math.max(d0,d1);if(!m||pt>m.pt)m={pt,P,l}}
  if(m&&area(m.P)>ar0*.6){Q=m.P;L=[...L];L[(i+1)%4]=m.l;mud=1;break}}if(!mud)break}
 return{ok:true,s:t.s,i:t.i,mn:t.mn,q:order(nq(Q))}}
// visão plana e pequena da folha para saber se uma faixa da beirada tem escrita
function retas(src,q){const s=shrink(src,1100),w=s.width,h=s.height,P=q.map(([x,y])=>[x*w,y*h]),n=600,M=homography([[0,0],[n,0],[n,n],[0,n]],P),I=amostra(ctx(s).getImageData(0,0,w,h).data,w,h,n,n,(x,y)=>{const z=M[6]*x+M[7]*y+1;return[(M[0]*x+M[1]*y+M[2])/z,(M[3]*x+M[4]*y+M[5])/z]}),t=tinta(ctx(I).getImageData(0,0,n,n).data,n,n),V=new Uint8Array(n*n),C=[];
 for(let i=0;i<n*n;i++){if(V[i]||t[i]<.17)continue;const f=[i];V[i]=1;let c=0,x0=n,x1=0,y0=n,y1=0;while(f.length){const p=f.pop(),x=p%n,y=p/n|0;c++;x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y);for(const[u,v]of[[1,0],[-1,0],[0,1],[0,-1]]){const a=x+u,b=y+v;if(a>=0&&b>=0&&a<n&&b<n&&!V[b*n+a]&&t[b*n+a]>=.17){V[b*n+a]=1;f.push(b*n+a)}}}if(c>10&&Math.max(x1-x0,y1-y0)<n*.3)C.push([(x0+x1)/2/n,(y0+y1)/2/n])}
 // d0 e d1: fundura do corte nas duas pontas do lado i
 return{vazia(i,d0,d1){let k=0;for(const[x,y]of C){const[a,p]=[[x,y],[y,1-x],[1-x,1-y],[1-y,x]][i];if(p>.006&&p<d0*(1-a)+d1*a-.008&&a>.02&&a<.98)k++}return k<=4}}}
/* ---- folha plana ---- */
// proporção da folha corrigida: perto de A4 vira A4 exata
function medidas(P){let W=(dist(P[0],P[1])+dist(P[3],P[2]))/2,H=(dist(P[0],P[3])+dist(P[1],P[2]))/2;const r=Math.max(W,H)/Math.min(W,H);if(r>1.24&&r<1.56){if(H>W)H=W*1.4142;else W=H*1.4142}return[W,H]}
// amostra a foto em qualquer mapa (X,Y)->foto, calculado numa malha para ser rápido
function amostra(S,w,h,W,H,mapa){const g=8,gw=Math.ceil(W/g)+2,gh=Math.ceil(H/g)+2,U=new Float32Array(gw*gh),Z=new Float32Array(gw*gh);for(let j=0;j<gh;j++)for(let i=0;i<gw;i++){const p=mapa(i*g,j*g);U[j*gw+i]=p[0];Z[j*gw+i]=p[1]}
 const o=mk(W,H),x=ctx(o),I=x.createImageData(W,H),D=I.data;for(let j=0,t=0;j<H;j++){const J=j/g|0,f=j/g-J;for(let i=0;i<W;i++,t+=4){const K=i/g|0,e=i/g-K,n=J*gw+K,a0=(1-e)*(1-f),a1=e*(1-f),a2=(1-e)*f,a3=e*f;
  const u=Math.min(w-1.01,Math.max(0,U[n]*a0+U[n+1]*a1+U[n+gw]*a2+U[n+gw+1]*a3)),v=Math.min(h-1.01,Math.max(0,Z[n]*a0+Z[n+1]*a1+Z[n+gw]*a2+Z[n+gw+1]*a3)),a=u|0,b=v|0,fx=u-a,fy=v-b,p=(b*w+a)*4;
  for(let c=0;c<3;c++)D[t+c]=(S[p+c]*(1-fx)+S[p+4+c]*fx)*(1-fy)+(S[p+w*4+c]*(1-fx)+S[p+w*4+4+c]*fx)*fy;D[t+3]=255}}
 x.putImageData(I,0,0);return o}
// segue a beirada verdadeira da folha perto de um lado, mesmo curva. Devolve o desvio em cada ponto
function beirada(d,w,h,lado,mg){
 const hor=lado%2==0,n=hor?w:h,prof=Math.round(mg*2),ini=lado==0?0:lado==3?0:(hor?h:w)-prof,C=new Float32Array(n*prof);
 const L=(x,y,e)=>Math.log(d[(y*w+x)*4+e]+12)*60,sg=lado==0||lado==3?1:-1;
 for(let i=0;i<n;i++)for(let k=2;k<prof-2;k++){const x=hor?i:ini+k,y=hor?ini+k:i;let b=0;for(let e=0;e<3;e++){const v=hor?(L(x,Math.min(h-1,y+2),e)+L(x,Math.min(h-1,y+1),e)-L(x,Math.max(0,y-1),e)-L(x,Math.max(0,y-2),e)):(L(Math.min(w-1,x+2),y,e)+L(Math.min(w-1,x+1),y,e)-L(Math.max(0,x-1),y,e)-L(Math.max(0,x-2),y,e)),q=v*sg;b=Math.max(b,q,-q*.45)}C[i*prof+k]=Math.min(12,b)}
 // caminho suave de maior contraste
 const A=new Float32Array(n*prof),B=new Int8Array(n*prof),pes=k=>-Math.abs(k-mg)/mg*7;for(let k=0;k<prof;k++)A[k]=C[k]+pes(k);
 for(let i=1;i<n;i++)for(let k=0;k<prof;k++){let v=-1e9,bj=0;for(let j=-1;j<=1;j++){const q=k+j;if(q<0||q>=prof)continue;const z=A[(i-1)*prof+q]-Math.abs(j)*4;if(z>v){v=z;bj=j}}A[i*prof+k]=v+C[i*prof+k]+pes(k);B[i*prof+k]=bj}
 let k=0,v=-1e9;for(let j=0;j<prof;j++)if(A[(n-1)*prof+j]>v){v=A[(n-1)*prof+j];k=j}const P=new Float32Array(n);let f=0;for(let i=n-1;i>=0;i--){P[i]=k;f+=C[i*prof+k]>7?1:0;k+=B[i*prof+k]}
 if(f/n<.45)return null;
 // curva de grau 4 ajustada com descarte de pontos fora
 const N=5,base=x=>[1,x,x*x,x**3,x**4],pw=new Float32Array(n).fill(1);let co=null;for(let r=0;r<4;r++){const M=Array.from({length:N},()=>Array(N).fill(0)),b=Array(N).fill(0);for(let i=0;i<n;i+=3){const t=i/(n-1)*2-1,q=base(t),p=pw[i]*(C[i*prof+P[i]]>5?1:.05);for(let a=0;a<N;a++){b[a]+=p*q[a]*P[i];for(let c=0;c<N;c++)M[a][c]+=p*q[a]*q[c]}}for(let a=0;a<N;a++)M[a][a]+=1e-3+(a>2?n*.004:0);co=solve(M,b);for(let i=0;i<n;i++){const t=i/(n-1)*2-1,e=Math.abs(P[i]-base(t).reduce((s,q,j)=>s+q*co[j],0));pw[i]=1/(1+(e/2)**2)}}
 return t=>{const q=base(t*2-1);return q.reduce((s,z,j)=>s+z*co[j],0)-mg}}
// luz do papel ao redor de cada ponto: tira letras e deixa sombra, dobra e cor do papel
function fundo(d,w,h,b,r){const gw=Math.ceil(w/b),gh=Math.ceil(h/b),bg=[];for(let e=0;e<3;e++){let g=new Float32Array(gw*gh);for(let Y=0;Y<gh;Y++)for(let X=0;X<gw;X++){const v=[];for(let y=Y*b;y<Math.min(h,Y*b+b);y+=2)for(let z=X*b;z<Math.min(w,X*b+b);z+=2)v.push(d[(y*w+z)*4+e]);v.sort((p,q)=>p-q);g[Y*gw+X]=v[v.length*.72|0]}
  const mm=(s,q,sg)=>{const f=(a,st,n,m,ln)=>{const o=new Float32Array(a.length);for(let j=0;j<m;j++)for(let i=0;i<n;i++){let v=-1e9;for(let k=-q;k<=q;k++){const c=i+k;if(c>=0&&c<n)v=Math.max(v,sg*a[j*ln+c*st])}o[j*ln+i*st]=sg*v}return o};return f(f(s,1,gw,gh,gw),gw,gh,gw,1)};
  bg.push(blur(mm(mm(g,r,1),r,-1),gw,gh,1))}
 return(e,x,y)=>{const u=Math.min(gw-1.001,Math.max(0,(x+.5)/b-.5)),v=Math.min(gh-1.001,Math.max(0,(y+.5)/b-.5)),X=u|0,Y=v|0,fx=u-X,fy=v-Y,X1=Math.min(gw-1,X+1),Y1=Math.min(gh-1,Y+1),g=bg[e];return(g[Y*gw+X]*(1-fx)+g[Y*gw+X1]*fx)*(1-fy)+(g[Y1*gw+X]*(1-fx)+g[Y1*gw+X1]*fx)*fy}}
// força da tinta em cada ponto, de 0 (papel) a 1
function tinta(d,w,h){const F=fundo(d,w,h,Math.max(5,Math.round(Math.max(w,h)/100)),4),s=new Float32Array(w*h);for(let y=0,i=0;y<h;y++)for(let x=0;x<w;x++,i++){let z=0,m=1;for(let e=0;e<3;e++){const r=Math.min(1,d[i*4+e]/Math.max(25,F(e,x,y)));z+=r*[.3,.55,.15][e];m=Math.min(m,r)}s[i]=1-(z*.65+m*.35)}return s}
// endireita as linhas: procura a deformação suave que deixa cada linha escrita na mesma altura
const TERMOS=[[1,0],[1,1],[1,2],[2,0],[2,1],[2,2],[3,0],[3,1]];
const desvio=(c,X,Y)=>{let s=0;for(let k=0;k<TERMOS.length;k++)if(c[k])s+=c[k]*X**TERMOS[k][0]*Y**TERMOS[k][1];return s};
function linhas(P,n,c0,fim){ // P: [x -1..1, y -1..1, peso]; n: altura em pixels
 const m=P.length/3,B=new Float32Array(TERMOS.length*m);for(let i=0;i<m;i++)TERMOS.forEach(([a,b],k)=>B[k*m+i]=P[i*3]**a*P[i*3+1]**b);
 const H=new Float32Array(n+120),nota=c=>{H.fill(0);for(let i=0;i<m;i++){let y=P[i*3+1];for(let k=0;k<c.length;k++)if(c[k])y-=c[k]*B[k*m+i];const v=(y+1)*n/2+60,a=v|0,f=v-a;if(a>=0&&a<n+119){H[a]+=P[i*3+2]*(1-f);H[a+1]+=P[i*3+2]*f}}let z=0;for(let i=2;i<H.length;i++)z+=H[i]*H[i]+.8*(H[i]-H[i-2])**2;let r=0;for(let k=0;k<c.length;k++)r+=c[k]*c[k]*(k<1?.4:k<3?3:6);return z*(1-r)};
 let c=[...c0],z0=nota(c0.map(()=>0)),z=nota(c);
 if(!c[0]){let b=0;for(let a=-.13;a<=.1301;a+=.005){const q=nota([a,0,0,0,0,0,0,0]);if(q>z){z=q;b=a}}c[0]=b}
 for(const p of[.02,.01,.005,.0025,.00125].filter(p=>p>=fim))for(let r=0;r<5;r++){let mud=0;for(let k=0;k<c.length;k++)for(const s of[p,-p,2*p,-2*p]){const t=[...c];t[k]+=s;if(Math.abs(t[k])>(k?.07:.15))continue;const q=nota(t);if(q>z*1.0004){z=q;c=t;mud=1}}if(!mud)break}
 return z>z0*1.006?c:c0.map(()=>0)}
// pontos de tinta; riscos longos (pautas, quadros) pesam mais
function pontos(s,w,h,vert){const o=[],on=i=>s[i]>.14,mx=Math.round(w*.03),my=Math.round(h*.03);const n=vert?h:w,m=vert?w:h,st=vert?w:1,ln=vert?1:w,R=new Uint16Array(w*h);
 // comprimento do risco, com 1 ponto de folga para os lados
 for(let j=1;j<m-1;j++){let a=-1,f=0;for(let i=0;i<=n;i++){const p=j*ln+i*st,q=i<n&&(on(p)||on(p-ln)||on(p+ln));if(q){if(a<0)a=i;f=0}else if(a>=0&&++f>1){const L=i-f-a+1;if(L>30)for(let k=a;k<i-f+1;k++)R[j*ln+k*st]=L;a=-1;f=0}}}
 for(let y=my;y<h-my;y++)for(let x=mx;x<w-mx;x++){const i=y*w+x;if(!on(i))continue;const L=R[i];if(vert&&L<60)continue;const pe=L>60?3:1;if(pe==1&&(x+y*2)%3)continue;vert?o.push(y/h*2-1,x/w*2-1,pe):o.push(x/w*2-1,y/h*2-1,pe)}return o}
// encontra a forma da folha: beiradas curvas e linhas escritas. Tudo vira um mapa único, aplicado uma vez só na foto
function folha(src,q){
 const s=shrink(src,2600),w=s.width,h=s.height,P=q.map(([x,y])=>[x*w,y*h]),[W0,H0]=medidas(P),k=760/Math.max(W0,H0),a=Math.round(W0*k),b=Math.round(H0*k),mg=Math.round(Math.max(a,b)*.045);
 const S=ctx(s).getImageData(0,0,w,h).data,M=homography([[mg,mg],[mg+a,mg],[mg+a,mg+b],[mg,mg+b]],P),pr=(x,y)=>{const z=M[6]*x+M[7]*y+1;return[(M[0]*x+M[1]*y+M[2])/z,(M[3]*x+M[4]*y+M[5])/z]};
 // lados que são a própria beirada da foto não têm o que seguir
 const fora=[0,1,2,3].map(i=>{const u=q[i],v=q[(i+1)%4],e=.012;return[0,1].some(c=>(u[c]<e&&v[c]<e)||(u[c]>1-e&&v[c]>1-e))});
 const A=mk(a+2*mg,b+2*mg),I0=amostra(S,w,h,A.width,A.height,pr),D0=ctx(I0).getImageData(0,0,A.width,A.height).data;
 const c=[0,1,2,3].map(l=>fora[l]?null:beirada(D0,A.width,A.height,l,mg)),zero=()=>0,[ct,cr,cb,cl]=c.map(f=>f||zero),fx=t=>(mg+t*a)/(a+2*mg),fy=t=>(mg+t*b)/(b+2*mg),ins=Math.max(a,b)*.005;
 // malha entre as quatro beiradas
 const T=u=>ct(fx(u))+(fora[0]?0:ins),Bo=u=>cb(fx(u))-(fora[2]?0:ins),E=v=>cl(fy(v))+(fora[3]?0:ins),R=v=>cr(fy(v))-(fora[1]?0:ins);
 const coons=(u,v)=>[mg+u*a+E(v)*(1-u)+R(v)*u,mg+v*b+T(u)*(1-v)+Bo(u)*v];
 const plano=(X,Y,c,g)=>{const x=X*2-1,y=Y*2-1,p=coons(X+(g?desvio(g,y,x)/2:0),Y+(c?desvio(c,x,y)/2:0));return pr(p[0],p[1])};
 let cy=TERMOS.map(()=>0),cx=null;
 for(let r=0;r<2;r++){const I=amostra(S,w,h,a,b,(x,y)=>plano(x/a,y/b,cy,cx)),d=ctx(I).getImageData(0,0,a,b).data,t=tinta(d,a,b),p=pontos(t,a,b,0);if(p.length>900){const n=linhas(p,b,TERMOS.map(()=>0),.00125);cy=cy.map((v,i)=>v+n[i])}
  const v=pontos(t,a,b,1);if(v.length>1500){const n=linhas(v,a,TERMOS.map(()=>0),.00125);if(n.every((z,i)=>Math.abs(z)<.045))cx=(cx||TERMOS.map(()=>0)).map((z,i)=>z+n[i])}}
 return{S,w,h,W0,H0,fora,mapa:(X,Y)=>plano(X,Y,cy,cx),cy,cx,curvas:c.map(f=>!!f)}}
/* ---- limpeza ---- */
// mesa, dedo, roupa ou pano que entrou pela beirada: área cheia (não é traço), de cor diferente da do papel ou bem escura
function alheio(d,w,h,mao){const L=Math.max(w,h),b=Math.max(3,Math.round(L/270)),gw=Math.ceil(w/b),gh=Math.ceil(h/b),n=gw*gh,g=[0,1,2].map(()=>new Float32Array(n));
 for(let Y=0;Y<gh;Y++)for(let X=0;X<gw;X++){const z=[0,0,0];let k=0;for(let y=Y*b;y<Math.min(h,Y*b+b);y++)for(let x=X*b;x<Math.min(w,X*b+b);x++,k++){const p=(y*w+x)*4;z[0]+=d[p];z[1]+=d[p+1];z[2]+=d[p+2]}for(let e=0;e<3;e++)g[e][Y*gw+X]=z[e]/k+4}
 const G=g.map(a=>blur(a,gw,gh,1)),med=f=>{const v=[];for(let i=0;i<n;i+=3)v.push(f(i));return v.sort((p,q)=>p-q)[v.length>>1]},rb=med(i=>G[0][i]/G[2][i]),rg=med(i=>G[0][i]/G[1][i]),lz=med(i=>G[1][i]);
 let M=new Uint8Array(n);for(let i=0;i<n;i++){const a=G[0][i]/G[2][i]/rb,c=G[0][i]/G[1][i]/rg,l=G[1][i]/lz;M[i]=a>1.32&&c>1.06||mao&&(a>1.4||a<.72||c<.8||l<.36)?1:0}
 const cresce=(m,r,v)=>{const f=(a,st,nn,mm,ln)=>{const o=new Uint8Array(n);for(let j=0;j<mm;j++)for(let i=0;i<nn;i++){let z=0;for(let k=-r;k<=r&&!z;k++){const q=i+k;if(q>=0&&q<nn&&a[j*ln+q*st]==v)z=1}o[j*ln+i*st]=z?v:1-v}return o};return f(f(m,1,gw,gh,gw),gw,gh,gw,1)};
 // abertura: some tudo que é fino como letra; sobra só área cheia. Depois volta ao contorno verdadeiro
 const N0=cresce(cresce(M,2,0),3,1),S=new Uint8Array(n),q=[];for(let i=0;i<n;i++){const x=i%gw,y=i/gw|0;if(N0[i]&&M[i]&&(x<3||y<3||x>gw-4||y>gh-4)){S[i]=1;q.push(i)}}
 let c=0;while(q.length){const p=q.pop(),x=p%gw,y=p/gw|0;c++;for(const[u,v]of[[1,0],[-1,0],[0,1],[0,-1]]){const a=x+u,e=y+v,k=e*gw+a;if(a>=0&&e>=0&&a<gw&&e<gh&&!S[k]&&N0[k]){S[k]=1;q.push(k)}}}
 if(!c||c>n*(mao?.3:.15))return null;const Z=cresce(S,mao?4:2,1);return i=>Z[((i/w|0)/b|0)*gw+((i%w)/b|0)]}
// papel todo branco: só fica o que é tinta. Apaga clipe, sombra de beirada e manchas
function limpa(d,w,h,mode,fora,mao){
 const fr0=alheio(d,w,h,mao),N=w*h,LL=Math.max(w,h),F=fundo(d,w,h,Math.max(8,Math.round(LL/100)),4),Fb=fundo(d,w,h,Math.max(4,Math.round(LL/260)),2),fx=LL*.07,s=new Float32Array(N),r=new Float32Array(N*3);
 // perto da beirada a luz do papel é medida de perto: some a mancha larga, fica o traço fino
 for(let y=0,i=0;y<h;y++)for(let x=0;x<w;x++,i++){let z=0,m=1;const b=mao?1:Math.min(1,Math.max(0,2-2*Math.min(x,y,w-1-x,h-1-y)/fx));for(let e=0;e<3;e++){const v=Math.min(1.05,d[i*4+e]/Math.max(25,F(e,x,y)*(1-b)+(b?Fb(e,x,y)*b:0)));r[i*3+e]=v;z+=v*[.3,.55,.15][e];m=Math.min(m,v)}s[i]=fr0&&fr0(i)?0:1-Math.min(1,z*.65+m*.35)}
 const t=blur(s,w,h,1),V=new Int32Array(N),C=[null],fr=.085,q=new Int32Array(N);
 for(let i=0;i<N;i++){if(V[i]||t[i]<fr)continue;const id=C.length;let a=0,b=1,n=0,nb=0,mx=0,x0=w,x1=0,y0=h,y1=0,cor=0;q[0]=i;V[i]=id;while(a<b){const p=q[a++],x=p%w,y=p/w|0;n++;if(Math.min(x,y,w-1-x,h-1-y)<LL*.014)nb++;if(t[p]>mx)mx=t[p];if(x<x0)x0=x;if(x>x1)x1=x;if(y<y0)y0=y;if(y>y1)y1=y;cor+=Math.max(r[p*3],r[p*3+1],r[p*3+2])-Math.min(r[p*3],r[p*3+1],r[p*3+2]);for(let j=-1;j<2;j++)for(let k=-1;k<2;k++){const X=x+k,Y=y+j;if(X<0||Y<0||X>=w||Y>=h)continue;const c=Y*w+X;if(!V[c]&&t[c]>=fr){V[c]=id;q[b++]=c}}}
  C.push({n,nb,mx,x0,x1,y0,y1,cor:cor/n,ok:true})}
 const L=Math.max(w,h),u=L/1000,clip=[],e=Math.round(3*u);
 for(let k=1;k<C.length;k++){const c=C[k],bw=c.x1-c.x0+1,bh=c.y1-c.y0+1;
  if(c.mx<.17||c.n<5*u*u||(c.mx<.24&&c.n<22*u*u)){c.ok=false;continue}
  if(!fora.some(z=>z)&&Math.min(c.x1,w-1-c.x0,c.y1,h-1-c.y0)<LL*.012){c.ok=false;continue}
  const enc=[c.y0<=e,c.x1>=w-1-e,c.y1>=h-1-e,c.x0<=e],i=enc.findIndex(z=>z);if(i<0)continue;if(mao&&enc.some((z,j)=>z&&!fora[j])&&c.nb>c.n*.25){c.ok=false;continue}if(c.mx<.3){c.ok=false;continue}
  const pf=[c.y1/h,1-c.x0/w,1-c.y0/h,c.x1/w];
  // faixa rasa encostada na beirada: sombra ou mesa
  if(enc.some((z,j)=>z&&!fora[j]&&pf[j]<.035)||enc.some((z,j)=>z&&fora[j]&&pf[j]<.012)){c.ok=false;continue}
  // clipe ou grampo: objeto estreito e cinza que entra pela beirada
  if(!fora[i]&&c.cor<.2&&(i%2?bh<h*.075&&bw<w*.3&&bw>bh*1.6:bw<w*.1&&bh<h*.22&&bh>bw*1.6)){c.ok=false;clip.push(c)}}
 const f=Math.round(7*u);for(const g of clip){const D=C.filter(c=>c&&c.ok&&c.x0>=g.x0-f&&c.x1<=g.x1+f&&c.y0>=g.y0-f&&c.y1<=g.y1+f);if(D.length>5)g.ok=true;else D.forEach(c=>c.ok=false)}
 // pontinho solto: longe de qualquer escrita ou, no manuscrito, bem mais claro que a caneta
 const G=C.filter(c=>c&&c.ok&&c.n>=60*u*u),fo=G.map(c=>c.mx).sort((a,b)=>a-b)[G.length>>1]||0,lon=LL*.03;
 if(mao)for(const c of C)if(c&&c.mx<fo*.45)c.ok=false;
 if(G.length)for(const c of C){if(!c||!c.ok||c.n>=130*u*u)continue;const ds=Math.min(...G.filter(g=>g!=c).map(g=>Math.max(g.x0-c.x1,c.x0-g.x1,g.y0-c.y1,c.y0-g.y1)));if(ds>lon&&(c.n<45*u*u||c.mx<fo*.75))c.ok=false}
 // tinta com borda suave; o resto fica branco
 const m=new Float32Array(N);for(let i=0;i<N;i++)if(V[i]&&C[V[i]].ok)m[i]=1;const mm=blur(m,w,h,Math.max(1,Math.round(1.2*u)));
 for(let i=0;i<N;i++){const a=Math.min(1,mm[i]*2.2),p=i*4;if(a<=0){d[p]=d[p+1]=d[p+2]=255;continue}let l=0;for(let c=0;c<3;c++){let v=Math.min(1,Math.max(0,(r[i*3+c]-.2)/.7));v=v**1.5;l+=v*[.3,.59,.11][c];d[p+c]=255*(1-a*(1-v))}
  if(mode=='pb'){const z=255*(1-a*(1-Math.min(1,Math.max(0,(l-.12)*1.35))));d[p]=d[p+1]=d[p+2]=z}}}
// manuscrito: a mão sobe, desce e faz curva. Acha cada linha escrita e devolve quanto cada ponto precisa subir ou descer
function nivela(c){const w=c.width,h=c.height,d=ctx(c).getImageData(0,0,w,h).data,on=i=>d[i*4+1]<170,jan=Math.round(w*.022),P=[];
 // miolo da letra em cada janelinha: a faixa com mais tinta, sem as pernas de cima e de baixo
 const alt=Math.max(4,Math.round(h*.007));
 for(let x0=0;x0+jan<=w;x0+=jan>>1){const R=new Float32Array(h);for(let y=0;y<h;y++){let n=0;for(let x=x0;x<x0+jan;x++)if(on(y*w+x))n++;R[y]=n}
  const S=new Float32Array(h);for(let y=alt;y<h-alt;y++){let z=0;for(let k=-alt;k<=alt;k++)z+=R[y+k];S[y]=z}
  for(let y=alt;y<h-alt;y++){if(S[y]<jan*alt*.16)continue;let ok=1;for(let k=-2*alt;k<=2*alt&&ok;k++)if(S[y+k]>S[y]||(S[y+k]==S[y]&&k<0))ok=0;if(ok)P.push([(x0+jan/2)/w*2-1,y/h*2-1,Math.min(1,S[y]/(jan*alt*.6))])}}
 if(P.length<25)return null;
 const n=1000,g=6,nota=c=>{const H=new Float32Array(n+200);for(const p of P){const y=p[1]-(c[0]*p[0]+c[1]*p[0]*p[1]+c[2]*p[0]*p[0]),k=Math.round((y+1)*n/2+100);if(k>0&&k<n+200)H[k]+=p[2]}const B=blur(blur(H,n+200,1,g),n+200,1,g);let z=0;for(const v of B)z+=v*v;return z*(1-c[0]*c[0]*2-c[1]*c[1]*8-c[2]*c[2]*12)};
 let co=[0,0,0],z=nota(co);for(let a=-.12;a<=.121;a+=.004){const q=nota([a,0,0]);if(q>z){z=q;co=[a,0,0]}}
 for(const p of[.012,.006,.003,.0015])for(let r=0;r<4;r++){let m=0;for(let k=0;k<3;k++)for(const s of[p,-p]){const t=[...co];t[k]+=s;if(Math.abs(t[k])>(k?.05:.13))continue;const q=nota(t);if(q>z*1.0005){z=q;co=t;m=1}}if(!m)break}
 // agora linha por linha
 const gl=(X,Y)=>co[0]*X+co[1]*X*Y+co[2]*X*X,H=new Float32Array(n+200);for(const p of P){const k=Math.round((p[1]-gl(p[0],p[1])+1)*n/2+100);if(k>0&&k<n+200)H[k]+=p[2]}const B=blur(blur(H,n+200,1,g),n+200,1,g),pk=[];
 for(let i=14;i<n+186;i++){let ok=B[i]>.12;for(let k=-14;k<=14&&ok;k++)if(B[i+k]>B[i]||(B[i+k]==B[i]&&k<0))ok=0;if(ok)pk.push(i)}
 const L=[];for(const k of pk){const y0=(k-100)/n*2-1;let Q=P.map(p=>[p[0],p[1]-gl(p[0],p[1])-y0,p[2]]).filter(p=>Math.abs(p[1])<.036);if(Q.length<7)continue;const xs=Q.map(p=>p[0]).sort((a,b)=>a-b),vao=xs[xs.length-2]-xs[1];if(vao<.5)continue;
  const N=vao>1.1?3:2;let f=[0,0,0],W=Q.map(p=>p[2]);for(let r=0;r<6;r++){const M=Array.from({length:N},()=>Array(N).fill(0)),b=Array(N).fill(0);Q.forEach((p,i)=>{const q=[1,p[0],p[0]*p[0]];for(let a=0;a<N;a++){b[a]+=W[i]*q[a]*p[1];for(let e=0;e<N;e++)M[a][e]+=W[i]*q[a]*q[e]}});for(let a=0;a<N;a++)M[a][a]+=a?.25*a:1e-4;f=[...solve(M,b),0,0].slice(0,3);W=Q.map((p,i)=>p[2]/(1+((p[1]-f[0]-f[1]*p[0]-f[2]*p[0]*p[0])/.007)**2))}
  if(Math.abs(f[1])>.045||Math.abs(f[2])>.03)continue;const en=Math.min(1,vao/1.1);L.push({y:y0,f:f.map(z=>z*en)})}
 return{co,L,d(X,Y){const g=gl(X,Y);if(!L.length)return g;const v=l=>l.f[1]*X+l.f[2]*X*X;let i=0;while(i<L.length&&L[i].y<Y)i++;if(!i)return g+v(L[0]);if(i==L.length)return g+v(L[i-1]);const t=(Y-L[i-1].y)/(L[i].y-L[i-1].y);return g+v(L[i-1])*(1-t)+v(L[i])*t}}}
// letra impressa: junta as letras vizinhas em linhas e mede a inclinação que sobrou em cada uma
function nivelaImp(c){const w=c.width,h=c.height,d=ctx(c).getImageData(0,0,w,h).data,V=new Uint8Array(w*h),C=[],on=k=>d[k*4+1]<150;
 for(let k=0;k<w*h;k++){if(V[k]||!on(k))continue;const f=[k];V[k]=1;let n=0,x0=w,x1=0,y0=h,y1=0;while(f.length){const p=f.pop(),x=p%w,y=p/w|0;n++;x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y);for(let j=-1;j<2;j++)for(let q=-1;q<2;q++){const a=x+q,b=y+j;if(a>=0&&b>=0&&a<w&&b<h&&!V[b*w+a]&&on(b*w+a)){V[b*w+a]=1;f.push(b*w+a)}}}const H=y1-y0+1;if(n>8&&H>5&&H<h*.05&&x1-x0<H*4)C.push({x0,x1,y0,y1,H})}
 C.sort((a,b)=>a.x0-b.x0);const L=[],usado=new Set();
 for(const c0 of C){if(usado.has(c0))continue;const l=[c0];let u=c0,b=c0.y1,H=c0.H;for(;;){let m=null,md=1e9;for(const e of C){if(usado.has(e)||e.x0<=u.x0||l.includes(e))continue;const g=e.x0-u.x1;if(g>H*2.2)continue;if(g<-H*.3||Math.abs(e.y1-b)>H*.22||e.H<H*.55||e.H>H*1.8)continue;if(g<md){md=g;m=e}}if(!m)break;l.push(m);u=m;b=b*.6+m.y1*.4;H=H*.8+m.H*.2}
  if(l.length<9)continue;const vao=(u.x1-c0.x0)/w*2;if(vao<.3)continue;l.forEach(e=>usado.add(e));
  let a0=0,a1=0,W=l.map(()=>1);for(let r=0;r<8;r++){let sw=0,sx=0,sy=0,xx=0,xy=0;l.forEach((e,i)=>{const x=(e.x0+e.x1)/w-1,y=e.y1/h*2-1,p=W[i];sw+=p;sx+=p*x;sy+=p*y;xx+=p*x*x;xy+=p*x*y});a1=(sw*xy-sx*sy)/(sw*xx-sx*sx||1);a0=(sy-a1*sx)/sw;W=l.map(e=>1/(1+((e.y1/h*2-1-a0-a1*((e.x0+e.x1)/w-1))/.0016)**2))}
  if(Math.abs(a1)>.03)continue;L.push({y:a0,s:a1,x:((c0.x0+u.x1)/w-1),p:vao*l.length})}
 if(L.length<2)return null;L.sort((a,b)=>a.y-b.y);
 // média suave na altura; perto de uma linha manda ela, longe das linhas volta a zero
 return{L,d(X,Y){let z=0,q=.04;for(const l of L){const p=l.p*Math.exp(-(((Y-l.y)/.055)**2));q+=p;z+=p*l.s*(X-l.x)}return z/q}}}
// foto -> documento: pag 'a4' põe o papel numa folha A4 branca; 'orig' deixa no tamanho do papel
function process(src,quad,o={}){const gi=((o.spin||0)%4+4)%4,spin=0,f=folha(src,[0,1,2,3].map(i=>quad[(i-gi+4)%4])),mode=o.mode||'cor',r=f.H0/f.W0,A4=2200,gr=o.pag!='orig';
 // papel com formato de folha ocupa a página; papelzinho fica menor
 const cheia=Math.abs(Math.max(r,1/r)-1.4142)<.02,esc=o.esc||(cheia?1:.62);let W,H;const deit=spin%2?r>1:r<1; // página deitada quando o papel é deitado
 let PW,PH;if(gr){PH=A4;PW=Math.round(A4/1.4142);if(cheia&&deit)[PW,PH]=[PH,PW];const cw=(spin%2?PH:PW),chh=(spin%2?PW:PH),k=Math.min(cw/f.W0,chh/f.H0)*esc;W=f.W0*k;H=f.H0*k}else{const k=Math.min(2000/Math.max(f.W0,f.H0),1.6);W=f.W0*k;H=f.H0*k}
 W=Math.round(W);H=Math.round(H);let mapa=f.mapa,mao=false,pr=null;
 // ensaio pequeno: se for escrito à mão, nivela as linhas antes de fazer a versão final
 if(mode!='original'){const k=1100/Math.max(W,H);for(let v=0;v<2;v++){const a=Math.round(W*k),b=Math.round(H*k),m0=mapa,c=amostra(f.S,f.w,f.h,a,b,(x,y)=>m0(x/a,y/b)),x=ctx(c),I=x.getImageData(0,0,a,b);limpa(I.data,a,b,mode,f.fora,mao);x.putImageData(I,0,0);if(!v)mao=manuscrito(c);if(spin%2)break;const n=(mao?nivela:nivelaImp)(c);if(!n)break;mapa=(X,Y)=>m0(X,Y+n.d(X*2-1,Y*2-1)/2);if(process.log)process.log(n)}}
 if(mao&&!(spin%2)&&mode!='original'){const k=1100/Math.max(W,H),a=Math.round(W*k),b=Math.round(H*k),m0=mapa,c=amostra(f.S,f.w,f.h,a,b,(x,y)=>m0(x/a,y/b)),x=ctx(c),I=x.getImageData(0,0,a,b);limpa(I.data,a,b,mode,f.fora,mao);x.putImageData(I,0,0);const v=prumo(c);if(process.log)process.log(v);if(v){pr=v;mapa=(X,Y)=>m0(X+v.b*(Y-v.y0),Y)}}
 let c=amostra(f.S,f.w,f.h,W,H,(x,y)=>mapa(x/W,y/H));
 if(mode!='original'){const x=ctx(c),I=x.getImageData(0,0,W,H);limpa(I.data,W,H,mode,f.fora,mao);x.putImageData(I,0,0);if(pr){x.fillStyle='#fff';for(let y=0;y<H;y++){const e=pr.b*(y/H-pr.y0)*W;e<0?x.fillRect(0,y,-e+4,1):x.fillRect(W-e-4,y,e+5,1)}}}
 c=turn(c,spin);if(!gr||(c.width==PW&&c.height==PH))return Object.assign(c,{esc,cheia});
 const p=mk(PW,PH),x=ctx(p);x.fillStyle='#fff';x.fillRect(0,0,PW,PH);x.drawImage(c,Math.round((PW-c.width)/2),cheia?Math.round((PH-c.height)/2):Math.round(Math.min((PH-c.height)/2,PH*.07)));return Object.assign(p,{esc,cheia})}
// prumo do manuscrito: o começo das linhas fica numa vertical
function prumo(c){const w=c.width,h=c.height,d=ctx(c).getImageData(0,0,w,h).data,R=new Float32Array(h);for(let y=0;y<h;y++)for(let x=0;x<w;x++)if(d[(y*w+x)*4+1]<170)R[y]++;
 const B=blur(R,1,h,Math.round(h*.006)),mx=[...B].sort((a,b)=>b-a)[h*.05|0]||1,P=[];let a=-1;for(let y=0;y<=h;y++){const on=y<h&&B[y]>mx*.16;if(on&&a<0)a=y;else if(!on&&a>=0){if(y-a>h*.01){// começos possíveis da linha: o primeiro traço e o que vem depois de cada vão (o marcador fica solto da palavra)
   const I=[];let vz=99;for(let x=0;x<w*.6&&I.length<4;x++){let n=0;for(let z=a;z<y;z++)if(d[(z*w+x)*4+1]<170)n++;if(n){if(vz>w*.009)I.push(x/w);vz=0}else vz++}if(I.length)P.push([(a+y)/2/h,I])}a=-1}}
 if(P.length<4)return null;let m=null,mn=0;for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){if(P[j][0]-P[i][0]<.1)continue;for(const u of P[i][1])for(const v of P[j][1]){const b=(v-u)/(P[j][0]-P[i][0]);if(Math.abs(b)>.13)continue;const Q=[];let er=0;for(const[y,I]of P){const e=u+b*(y-P[i][0]),x=I.reduce((s,k)=>Math.abs(k-e)<Math.abs(s-e)?k:s);if(Math.abs(x-e)<.013){Q.push([y,x]);er+=Math.abs(x-e)}}const nt=Q.length-Math.abs(b)*18-er*12;if(!m||nt>mn){m=Q;mn=nt}}}
 if(!m||m.length<4||m.length<P.length*.55)return null;const n=m.length,y0=m.reduce((s,p)=>s+p[0],0)/n,x0=m.reduce((s,p)=>s+p[1],0)/n,b=m.reduce((s,p)=>s+(p[0]-y0)*(p[1]-x0),0)/m.reduce((s,p)=>s+(p[0]-y0)**2,0);return Math.abs(b)<.004?null:{b,y0,n}}
const warp=(s,q)=>process(s,q,{mode:'original',pag:'orig'}),clean=c=>c;
// letra impressa fica alinhada e com alturas iguais; a escrita à mão, não
function manuscrito(I){const s=shrink(I,1600),w=s.width,h=s.height,d=ctx(s).getImageData(0,0,w,h).data,V=new Uint8Array(w*h),C=[],on=k=>d[k*4+1]<150;for(let k=0;k<w*h;k++){if(V[k]||!on(k))continue;const f=[k];V[k]=1;let n=0,x0=w,x1=0,y0=h,y1=0;while(f.length){const p=f.pop(),x=p%w,y=p/w|0;n++;x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y);for(let j=-1;j<2;j++)for(let q=-1;q<2;q++){const a=x+q,b=y+j;if(a>=0&&b>=0&&a<w&&b<h&&!V[b*w+a]&&on(b*w+a)){V[b*w+a]=1;f.push(b*w+a)}}}if(n>12&&y1-y0>6&&x1-x0<w*.4)C.push([y1-y0+1,y1])}
 if(C.length<12)return false;let a=0;for(const c of C)if(C.filter(e=>Math.abs(e[1]-c[1])<=1.5&&Math.abs(e[0]-c[0])<=2).length>4)a++;return a/C.length<.25}
function turn(src,n){n=(n%4+4)%4;if(!n)return src;const o=n%2?mk(src.height,src.width):mk(src.width,src.height),x=ctx(o);x.translate(o.width/2,o.height/2);x.rotate(n*Math.PI/2);x.drawImage(src,-src.width/2,-src.height/2);return o}
// foto de exemplo: folha torta, em mesa de madeira, com sombra
function example(Q=[[260,170],[985,255],[1060,1290],[120,1215]],tom=['#8a5a36','#5f3b22']){
 const W=700,H=990,p=mk(W,H),x=ctx(p);x.fillStyle='#fff';x.fillRect(0,0,W,H);x.fillStyle='#1f5f8f';x.fillRect(60,60,56,56);x.fillStyle='#fff';x.fillRect(82,70,12,36);x.fillRect(70,82,36,12);
 x.fillStyle='#1b1b22';x.font='bold 34px Arial';x.fillText('Clínica Modelo',136,92);x.font='18px Arial';x.fillText('Documento fictício de exemplo',136,118);x.fillRect(60,146,580,3);
 x.font='bold 30px Arial';x.fillText('Receituário',60,214);x.font='22px Arial';['Paciente: Pessoa A','','Uso oral','','1. Medicamento Exemplo 500 mg','    Tomar 1 comprimido a cada 12 horas','    por 7 dias.','','2. Vitamina Exemplo','    Tomar 1 cápsula ao dia, pela manhã.','','Retorno em 30 dias.'].forEach((t,i)=>x.fillText(t,60,268+i*36));
 x.strokeStyle='#1b3f9c';x.lineWidth=3;x.beginPath();x.moveTo(380,800);x.bezierCurveTo(410,730,430,850,460,780);x.bezierCurveTo(480,730,500,830,530,790);x.lineTo(600,775);x.stroke();x.fillRect(360,822,270,2);x.font='18px Arial';x.fillText('Dra. Helena Prado',415,848);x.fillText('28/12/2026',60,848);
 x.strokeStyle='#b3263a';x.lineWidth=3;x.strokeRect(80,730,190,62);x.fillStyle='#b3263a';x.font='bold 20px Arial';x.fillText('CARIMBO',125,768);
 const w=1200,h=1500,o=mk(w,h),y=ctx(o),g=y.createLinearGradient(0,0,w,h);g.addColorStop(0,tom[0]);g.addColorStop(1,tom[1]);y.fillStyle=g;y.fillRect(0,0,w,h);
 for(let i=0;i<70;i++){y.strokeStyle=`rgba(40,20,8,${.05+i%5*.03})`;y.lineWidth=1+i%4;y.beginPath();y.moveTo(0,i*22);y.bezierCurveTo(400,i*22+20*Math.sin(i),800,i*22-18*Math.cos(i*2),w,i*22+8);y.stroke()}
 y.save();y.shadowColor='#0009';y.shadowBlur=30;y.shadowOffsetX=12;y.shadowOffsetY=16;y.fillStyle='#ddd';y.beginPath();Q.forEach(q=>y.lineTo(...q));y.fill();y.restore();
 const M=homography(Q,[[0,0],[W,0],[W,H],[0,H]]),S=x.getImageData(0,0,W,H).data,I=y.getImageData(0,0,w,h),D=I.data;
 for(let j=0,t=0;j<h;j++)for(let i=0;i<w;i++,t+=4){const z=M[6]*i+M[7]*j+1,u=(M[0]*i+M[1]*j+M[2])/z,v=(M[3]*i+M[4]*j+M[5])/z;if(u>=0&&v>=0&&u<W-1&&v<H-1){const a=u|0,b=v|0,fx=u-a,fy=v-b,p=(b*W+a)*4,e=[1,.95,.84];for(let c=0;c<3;c++)D[t+c]=e[c]*((S[p+c]*(1-fx)+S[p+4+c]*fx)*(1-fy)+(S[p+W*4+c]*(1-fx)+S[p+W*4+4+c]*fx)*fy)}
  const s=1/(1+Math.exp(-(i*.8+j*.55-1010)/45)),l=(1.0-.22*j/h)*(1-.42*s);D[t]*=l;D[t+1]*=l;D[t+2]*=l*1.03}
 y.putImageData(I,0,0);return o}
return{shrink,detect,process,warp,clean,turn,example,folha,manuscrito}})();
// PDF simples: uma imagem JPEG por página, em tamanho A4 quando a proporção é de folha
const PDF=(()=>{
const bytes=b=>{const s=atob(b),a=new Uint8Array(s.length);for(let i=0;i<s.length;i++)a[i]=s.charCodeAt(i);return a};
const b64=a=>{let s='';for(let i=0;i<a.length;i+=32768)s+=String.fromCharCode.apply(null,a.subarray(i,i+32768));return btoa(s)};
function make(P){const parts=[],off=[];let n=0;const add=x=>{const a=typeof x=='string'?Uint8Array.from(x,c=>c.charCodeAt(0)):x;parts.push(a);n+=a.length},obj=(i,f)=>{off[i]=n;add(i+' 0 obj\n');f();add('\nendobj\n')};
 add('%PDF-1.4\n%\xe2\xe3\xcf\xd3\n');obj(1,()=>add('<</Type/Catalog/Pages 2 0 R>>'));obj(2,()=>add(`<</Type/Pages/Count ${P.length}/Kids[${P.map((_,i)=>3+i*3+' 0 R').join(' ')}]>>`));
 P.forEach((p,i)=>{const k=3+i*3;if(p.c){obj(k,()=>add(`<</Type/Page/Parent 2 0 R/MediaBox[0 0 ${p.w.toFixed(2)} ${p.h.toFixed(2)}]/Resources<</Font<</F ${k+1} 0 R>>>>/Contents ${k+2} 0 R>>`));obj(k+1,()=>add('<</Type/Font/Subtype/Type1/BaseFont/Helvetica/Encoding/WinAnsiEncoding>>'));obj(k+2,()=>add(`<</Length ${p.c.length}>>\nstream\n${p.c}\nendstream`));return}const r=Math.max(p.w,p.h)/Math.min(p.w,p.h),a4=Math.abs(r-1.414)<.02;let w=p.w<p.h?595.28:841.89;if(!a4)w=p.w<p.h?595.28:Math.min(841.89,595.28);const W=w.toFixed(2),H=(w*p.h/p.w).toFixed(2),j=bytes(p.j),c=`q ${W} 0 0 ${H} 0 0 cm /I Do Q`;
  obj(k,()=>add(`<</Type/Page/Parent 2 0 R/MediaBox[0 0 ${W} ${H}]/Resources<</XObject<</I ${k+1} 0 R>>>>/Contents ${k+2} 0 R>>`));
  obj(k+1,()=>{add(`<</Type/XObject/Subtype/Image/Width ${p.w}/Height ${p.h}/ColorSpace/DeviceRGB/BitsPerComponent 8/Filter/DCTDecode/Length ${j.length}>>\nstream\n`);add(j);add('\nendstream')});
  obj(k+2,()=>add(`<</Length ${c.length}>>\nstream\n${c}\nendstream`))});
 const x=n,t=3+P.length*3;add(`xref\n0 ${t}\n0000000000 65535 f \n`);for(let i=1;i<t;i++)add(String(off[i]).padStart(10,'0')+' 00000 n \n');add(`trailer\n<</Size ${t}/Root 1 0 R>>\nstartxref\n${x}\n%%EOF`);
 const o=new Uint8Array(n);let z=0;for(const a of parts){o.set(a,z);z+=a.length}return b64(o)}
// devolve as páginas do PDF como imagens
function pages(b){const a=bytes(b),s=atob(b),re=/\/DCTDecode\/Length (\d+)>>\nstream\n/g,o=[];let x;while((x=re.exec(s))){const i=x.index+x[0].length,n=+x[1];o.push(URL.createObjectURL(new Blob([a.subarray(i,i+n)],{type:'image/jpeg'})));re.lastIndex=i+n}if(!o.length)throw new Error('este PDF não abre aqui; use “Abrir PDF”.');return o}
// páginas de imagem de um PDF do app, para montar outro PDF
function fotos(b){const s=atob(b),re=/\/Width (\d+)\/Height (\d+)[^\n]*\/DCTDecode\/Length (\d+)>>\nstream\n/g,o=[];let x;while((x=re.exec(s))){const i=x.index+x[0].length,n=+x[3];o.push({w:+x[1],h:+x[2],j:btoa(s.substr(i,n))});re.lastIndex=i+n}return o}
// primeira página em base64
function first(b){const s=atob(b),x=/\/DCTDecode\/Length (\d+)>>\nstream\n/.exec(s);return btoa(s.substr(x.index+x[0].length,+x[1]))}
return{make,fotos,pages,bytes,first}})();
// folha digitada: põe cada linha da transcrição no mesmo lugar em que foi escrita à mão, numa folha A4
const Folha=(()=>{
const W=595.28,H=841.89,FT='Helvetica, Arial, "Liberation Sans", sans-serif',cx=document.createElement('canvas').getContext('2d');
const larg=(t,f)=>{cx.font='100px '+FT;return cx.measureText(t).width*f/100};
const med=a=>[...a].sort((x,y)=>x-y)[a.length>>1],q1=a=>[...a].sort((x,y)=>x-y)[a.length*.15|0];
const semMarca=t=>t.replace(/\s*\[\?\]/g,'');
const MARCA=/^([-–•*]|✓|✔|\[x\]|\[ \])\s*/i;
const visto=(x,b,g)=>({k:'l',w:g*.1,p:[[x,b-g*.3],[x+g*.22,b-g*.05],[x+g*.66,b-g*.66]]});
// caixinha vazia ou com o visto; "h" é a área que aceita o toque
const caixa=(ops,x,b,g,l)=>{ops.push({k:'l',w:g*.07,p:[[x,b],[x+g*.64,b],[x+g*.64,b-g*.64],[x,b-g*.64],[x,b]]});if(l.k=='b')ops.push({k:'l',w:g*.13,c:'#0f7a45',p:[[x+g*.12,b-g*.34],[x+g*.29,b-g*.13],[x+g*.72,b-g*.78]]});ops.push({k:'h',x:x-g*.6,y:b-g*1.15,w:g*1.75,h:g*1.65,n:l.n,on:l.k=='b'})};
// linhas: [{p,x,y,w,t,s,y2}], x, y e w em milésimos da página; t "{" é uma chave que vai de y a y2
function monta(linhas,deitada){const PW=deitada?H:W,PH=deitada?W:H,ops=[],ch=linhas.filter(l=>l.t=='{'&&l.y2>l.y);
 const T=linhas.filter(l=>l.t!='{'&&l.t.trim()).map(l=>{const t=l.t.trim(),m=MARCA.exec(t),k=m?/^\[x\]/i.test(m[1])?'b':/[✓✔]/.test(m[1])?'v':m[1]=='[ ]'?'o':/[•*]/.test(m[1])?'•':'-':'';return{x:l.x/1000*PW,y:l.y/1000*PH,w:Math.max(8,l.w/1000*PW),t:m?t.slice(m[0].length):t,k,s:l.s,n:l.n,b:l.b}}).sort((a,b)=>a.y-b.y),L=T.filter(l=>l.t),soltos=T.filter(l=>!l.t);
 if(!L.length)return{w:PW,h:PH,ops,f:0};
 // folha já organizada: cada linha fica exatamente onde foi posta
 const org=L.every(l=>l.b);
 // tamanho da letra: o que faz a linha digitada ter a largura da escrita, sem encostar na linha de baixo
 const lar=(l,f)=>larg(semMarca(l.t),f)+(l.k?f*.95:0);let f=med(L.map(l=>l.w/lar(l,1)));
 const cruza=(a,b)=>Math.min(a.x+a.w,b.x+b.w)-Math.max(a.x,b.x)>0;
 // linhas na mesma altura ficam na mesma base
 const R=[];if(!org)for(const l of L){const r=R.find(r=>Math.abs(r.y-l.y)<Math.max(5,f*.5)&&!r.l.some(o=>cruza(o,l)));if(r){r.l.push(l);r.y=r.l.reduce((s,o)=>s+o.y,0)/r.l.length}else R.push({y:l.y,l:[l]})}R.forEach(r=>r.l.forEach(l=>l.y=r.y));
 const dy=[];L.forEach((l,i)=>{const n=L.slice(i+1).filter(o=>o.y>l.y+2&&cruza(l,o)).sort((a,b)=>a.y-b.y)[0];if(n)dy.push(n.y-l.y)});
 f=org?Math.min(30,Math.max(5,f)):Math.min(22,Math.max(8,f));if(!org&&dy.length)f=Math.min(f,Math.max(7,q1(dy)*.8));
 // começos parecidos viram a mesma margem; linha centrada continua centrada
 const cen=l=>!org&&!l.k&&l.x>PW*.2&&Math.abs(l.x+l.w/2-PW/2)<PW*.035;const alinha=A=>{const G=[];for(const l of[...A].sort((a,b)=>a.x-b.x)){const g=G[G.length-1];if(g&&l.x-g[g.length-1].x<PW*.022&&l.x-g[0].x<PW*.07)g.push(l);else G.push([l])}G.forEach(g=>{const x=Math.max(22,med(g.map(l=>l.x)));g.forEach(l=>l.x=x)});return G.map(g=>g[0].x)};
 // linhas com marcador e sem marcador têm margens próprias; texto sem marcador encosta na margem do texto com marcador
 if(!org){const mg=alinha(L.filter(l=>l.k)).map(x=>x+f*.95);alinha(L.filter(l=>!l.k&&!cen(l)));L.forEach(l=>{if(!l.k&&!cen(l)){const x=mg.find(x=>Math.abs(x-l.x)<PW*.022);if(x)l.x=x}})}
 for(const l of L){let g=f;const c=cen(l),viz=L.filter(o=>o!=l&&(org?Math.abs(o.y-l.y)<f*.6:o.y==l.y)&&o.x>l.x).map(o=>o.x-8),lim=Math.min(PW-20,...viz);let w=lar(l,g);if(c)l.x=l.x+l.w/2-w/2;if(l.x+w>lim){if((lim-l.x)/w<.84&&!viz.length&&w<PW-44&&l.x>PW*.3)l.x=lim-w;else{g=Math.max(5,g*(lim-l.x)/w);w=lar(l,g)}}
  const b=l.y+g*.34;let x=l.x;l.ini=x+(l.k?g*.95:0);if(l.k){if(l.k=='v')ops.push(visto(x,b,g));else if(l.k=='o'||l.k=='b')caixa(ops,x,b,g,l);else ops.push({k:'t',x:x+(l.k=='•'?g*.12:0),y:b,f:g,t:l.k=='•'?'•':'–'});x+=g*.95}
  // palavra em dúvida: fundo amarelo
  const t=semMarca(l.t),re=/(\S+)\s*\[\?\]/g;let z;while((z=re.exec(l.t))){const an=semMarca(l.t.slice(0,z.index));ops.push({k:'r',x:x+larg(an,g)-1,y:b-g*.8,w:larg(z[1],g)+2,h:g*1.05})}
  ops.push({k:'t',x,y:b,f:g,t,n:l.n});if(l.s)ops.push({k:'l',w:Math.max(.6,g*.06),p:[[x,b+g*.2],[x+larg(t,g),b+g*.2]]})}
 for(const c of ch){const a=c.y/1000*PH,b=c.y2/1000*PH,x0=c.x/1000*PW,d=L.filter(l=>l.y>a-f*.6&&l.y<b+f*.6&&l.ini>x0-f&&l.x<x0+PW*.2).map(l=>l.ini),x=d.length?Math.min(...d)-7:x0,m=(a+b)/2,e=4;ops.push({k:'l',w:.8,p:[[x+e,a],[x+1,a+e],[x+1,m-e],[x-e+1,m],[x+1,m+e],[x+1,b-e],[x+e,b]]})}
 // marcador solto fica à esquerda da chave ou do texto que ele marca
 for(const l of soltos){const d=L.filter(o=>Math.abs(o.y-l.y)<f*2&&o.ini>l.x-f&&o.x<l.x+PW*.2).map(o=>o.ini),x=d.length?Math.min(l.x,Math.min(...d)-7-f):l.x,b=l.y+f*.34;if(l.k=='v')ops.push(visto(x,b,f));else if(l.k=='o'||l.k=='b')caixa(ops,x,b,f,l);else ops.push({k:'t',x:Math.max(8,x),y:b,f,t:l.k=='-'?'–':'•'})}
 return{w:PW,h:PH,f,ops:[...ops.filter(o=>o.k=='r'),...ops.filter(o=>o.k!='r')]}}
// rabiscos: pontos em quartos de ponto tipográfico, cada passo em duas letras
const AB='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_';
const reta=(p,a,b)=>{const x=b[0]-a[0],y=b[1]-a[1],n=x*x+y*y,t=n?Math.max(0,Math.min(1,((p[0]-a[0])*x+(p[1]-a[1])*y)/n)):0;return Math.hypot(p[0]-a[0]-t*x,p[1]-a[1]-t*y)};
const enxuga=(P,e)=>{if(P.length<3)return P;const v=new Uint8Array(P.length),pi=[[0,P.length-1]];v[0]=v[P.length-1]=1;while(pi.length){const[a,b]=pi.pop();let m=0,k=0;for(let i=a+1;i<b;i++){const d=reta(P[i],P[a],P[b]);if(d>m){m=d;k=i}}if(m>e){v[k]=1;pi.push([a,k],[k,b])}}return P.filter((_,i)=>v[i])};
function grava(P){const q=enxuga(P,.3).map(p=>[Math.round(p[0]*4),Math.round(p[1]*4)]);let[x,y]=q[0],d='';for(const[a,b]of q.slice(1)){const n=Math.max(1,Math.ceil(Math.max(Math.abs(a-x),Math.abs(b-y))/31)),x0=x,y0=y;for(let i=1;i<=n;i++){const u=Math.round(x0+(a-x0)*i/n),v=Math.round(y0+(b-y0)*i/n);if(u==x&&v==y)continue;d+=AB[u-x+32]+AB[v-y+32];x=u;y=v}}return{x:q[0][0],y:q[0][1],d}}
const solta=r=>{let x=r.x,y=r.y;const o=[[x/4,y/4]];for(let i=0;i+1<(r.d||'').length;i+=2){x+=AB.indexOf(r.d[i])-32;y+=AB.indexOf(r.d[i+1])-32;o.push([x/4,y/4])}return o};
const meio=(a,b)=>[(a[0]+b[0])/2,(a[1]+b[1])/2];
const curva=P=>{const f=p=>n2(p[0])+' '+n2(p[1]);if(P.length<3){const b=P[1]||[P[0][0]+.1,P[0][1]];return`M${f(P[0])}L${f(b)}`}let s='M'+f(P[0])+'L'+f(meio(P[0],P[1]));for(let i=1;i<P.length-1;i++)s+=`Q${f(P[i])} ${f(meio(P[i],P[i+1]))}`;return s+'L'+f(P[P.length-1])};
// marca-texto fica por baixo das letras; caneta e texto, por cima
function risca(F,R){const C=Editor.CORES,L=Editor.LUZ,baixo=[],cima=[];for(const r of R){const c=(r.k=='m'?L:C)[r.c]||C[0];if(r.k=='t')cima.push({k:'t',x:r.x/4,y:r.y/4,f:15,t:r.t,c:c[1]});else(r.k=='m'?baixo:cima).push({k:'c',w:r.k=='m'?13:r.k=='g'?2.8:1.3,c:c[1],p:solta(r)})}return{...F,ops:[...baixo,...F.ops,...cima]}}
const toca=(r,x,y,d)=>{if(r.k=='t')return x>r.x/4-d&&x<r.x/4+larg(r.t,15)+d&&y>r.y/4-12-d/2&&y<r.y/4+3+d/2;const P=solta(r),w=d+(r.k=='m'?6:1);return P.length<2?Math.hypot(P[0][0]-x,P[0][1]-y)<w:P.some((p,i)=>i&&reta([x,y],P[i-1],p)<w)};
const n2=v=>+v.toFixed(2),E=s=>s.replace(/[&<>"]/g,c=>'&#'+c.charCodeAt(0)+';');
const svg=(F,rot)=>`<svg class="dig" viewBox="0 0 ${F.w} ${F.h}" role="img" aria-label="${E(rot)}"><rect width="${F.w}" height="${F.h}" fill="#fff"/>${F.ops.map(o=>o.k=='r'?`<rect x="${n2(o.x)}" y="${n2(o.y)}" width="${n2(o.w)}" height="${n2(o.h)}" rx="2" fill="#ffe27a"/>`:o.k=='h'?`<rect class="toque" data-cx="${o.n}" x="${n2(o.x)}" y="${n2(o.y)}" width="${n2(o.w)}" height="${n2(o.h)}" fill="#fff" fill-opacity="0"><title>${o.on?'Tirar o visto':'Pôr o visto'}</title></rect>`:o.k=='c'?`<path d="${curva(o.p)}" fill="none" stroke="${o.c}" stroke-width="${o.w}" stroke-linecap="round" stroke-linejoin="round"/>`:o.k=='l'?`<polyline points="${o.p.map(p=>p.map(n2).join()).join(' ')}" fill="none" stroke="${o.c||'#1b1d26'}" stroke-width="${n2(o.w)}" stroke-linecap="round" stroke-linejoin="round"/>`:`<text x="${n2(o.x)}" y="${n2(o.y)}" font-size="${n2(o.f)}" fill="${o.c||'#1b1d26'}" font-family='${FT}' xml:space="preserve">${E(o.t)}</text>`).join('')}</svg>`;
// letras do PDF: tabela WinAnsi, que tem todos os acentos do português
const WA={'€':128,'‚':130,'„':132,'…':133,'‘':145,'’':146,'“':147,'”':148,'•':149,'–':150,'—':151,'™':153},TR={'→':'->','←':'<-','≥':'>=','≤':'<=','✓':'x','✔':'x','−':'-','\u2009':' ','\u202f':' '};
const pdfT=t=>[...t.normalize('NFC')].map(c=>TR[c]||c).join('').split('').map(c=>{let k=WA[c]||c.charCodeAt(0);if(k>255||(k>126&&k<160&&!WA[c])){const b=c.normalize('NFD')[0];k=b.charCodeAt(0);if(k>126)k=63}return k==40||k==41||k==92?'\\'+String.fromCharCode(k):k<32?' ':String.fromCharCode(k)}).join('');
const rgb=c=>[1,3,5].map(i=>n2(parseInt(c.substr(i,2),16)/255)).join(' ');
const curvaPdf=(P,H)=>{const f=p=>n2(p[0])+' '+n2(H-p[1]);if(P.length<3){const b=P[1]||[P[0][0]+.1,P[0][1]];return`${f(P[0])} m ${f(b)} l`}let a=meio(P[0],P[1]),s=`${f(P[0])} m ${f(a)} l`;for(let i=1;i<P.length-1;i++){const q=P[i],b=meio(q,P[i+1]),u=p=>[p[0]+(q[0]-p[0])*2/3,p[1]+(q[1]-p[1])*2/3];s+=` ${f(u(a))} ${f(u(b))} ${f(b)} c`;a=b}return s+` ${f(P[P.length-1])} l`};
const pdf=F=>'0.106 0.114 0.149 rg 0.106 0.114 0.149 RG 1 J 1 j\n'+F.ops.filter(o=>o.k!='h').map(o=>{const s=o.k=='r'?`q 1 0.886 0.478 rg ${n2(o.x)} ${n2(F.h-o.y-o.h)} ${n2(o.w)} ${n2(o.h)} re f Q`:o.k=='c'?`${n2(o.w)} w ${curvaPdf(o.p,F.h)} S`:o.k=='l'?`${n2(o.w)} w ${o.p.map((p,i)=>`${n2(p[0])} ${n2(F.h-p[1])} ${i?'l':'m'}`).join(' ')} S`:`BT /F ${n2(o.f)} Tf ${n2(o.x)} ${n2(F.h-o.y)} Td (${pdfT(o.t)}) Tj ET`;return o.c?`q ${rgb(o.c)} rg ${rgb(o.c)} RG ${s} Q`:s}).join('\n');
return{larg,monta,svg,pdf,risca,grava,solta,curva,toca}})();
// tela para organizar os itens da folha digitada e rabiscar nela
const Editor=(()=>{
const CORES=[['Preto','#1b1d26'],['Azul','#1d4ed8'],['Vermelho','#d0242f'],['Verde','#0f7a45']],LUZ=[['Amarelo','#fff07a'],['Azul','#b9e3ff'],['Rosa','#ffc9dd'],['Verde','#c6f2c0']];
const IC={arr:'M5 8h14M5 12h14M5 16h14',x:'M7 7l10 10M17 7 7 17',caneta:'M5 19l1-4L16 5l3 3L9 18zM14 7l3 3',grossa:'M5 19l1-5L15 4l5 5L10 18zM4 21h7',luz:'M7 14l7-9 5 4-7 9zM7 14l5 4M9 16l-2 4H4l2-3',borracha:'M4 15l9-9 6 6-7 7H8zM9 10l6 6M8 19h12',texto:'M5 7V5h14v2M12 5v14M9 19h6',volta:'M9 7 4 12l5 5M4 12h10a5 5 0 0 1 0 10',mais:'M12 5v14M5 12h14',menos:'M5 12h14'};
const i=n=>`<svg class="i" viewBox="0 0 24 24" aria-hidden="true"><path d="${IC[n]}"/></svg>`,esc=t=>String(t).replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const RE=/^([-–•*]|✓|✔|\[x\]|\[ \])\s*/i,med=a=>[...a].sort((x,y)=>x-y)[a.length>>1];
const parte=t=>{const m=RE.exec(t);return m?{k:/^\[x\]/i.test(m[1])?'[x]':m[1]=='[ ]'?'[ ]':/[✓✔]/.test(m[1])?'✓':/[-–]/.test(m[1])?'-':'•',r:t.slice(m[0].length)}:{k:'',r:t}};
// uma folha vira caixas, uma por ideia: do marcador (ou começo da linha) até o fim da ideia, sem misturar colunas
function blocos(linhas,PW,PH){const vazio={col:1,top:60,h:32,f:14,x:48,B:[]};let T=linhas.filter(l=>l.t!='{'&&l.t.trim()&&l.t.trim()!='|').map(l=>({...l,t:l.t.trim(),h0:l.y})).sort((a,b)=>a.y-b.y||a.x-b.x);const C=linhas.filter(l=>l.t=='{').map(l=>({...l,y2:l.y2||l.y}));if(!T.length)return vazio;
 const f=Math.min(20,Math.max(9,Folha.monta(linhas,PW>PH).f||14)),txt=T.filter(l=>parte(l.t).r),cruza=(a,b)=>Math.min(a.x+a.w,b.x+b.w)-Math.max(a.x,b.x)>0,dif=txt.map(l=>{const n=txt.find(o=>o.y>l.y+12&&cruza(l,o));return n?n.y-l.y:0}).filter(Boolean),pronta=T.every(l=>l.b);let h=dif.length?med(dif):36;
 // folha já organizada: o espaço é o que há entre o fim de uma ideia e o começo da seguinte
 if(pronta){const v=txt.map((l,n)=>{const o=txt.slice(n+1).find(o=>cruza(l,o));return o&&o.b!=l.b&&!(l.s&&!parte(l.t).k)?o.y-l.y:0}).filter(Boolean);if(v.length)h=med(v)}
 const x0=Math.min(...txt.map(l=>l.x)),y0=txt[0];
 // seta ou risquinho sozinho ao lado de um texto faz parte dele
 if(!pronta)T=T.filter(l=>{if(/[\p{L}\d]/u.test(l.t)||parte(l.t).k)return true;const v=txt.filter(o=>o!=l&&/[\p{L}\d]/u.test(o.t)&&o.x<l.x&&Math.abs(o.y-l.y)<h*.45).sort((a,b)=>b.x-a.x)[0];if(v)v.t+=' '+l.t;return!v});
 // segunda coluna: textos que começam à direita do fim de outro texto da mesma altura
 const tit=y0&&y0.s&&!parte(y0.t).k&&y0.x-x0>60?y0:null,dir=txt.filter(l=>l!=tit&&/[\p{L}\d]/u.test(l.t)&&l.x-x0>260&&txt.some(o=>o!=tit&&o!=l&&o.x-x0<200&&Math.abs(o.y-l.y)<h*.8&&o.x+o.w<=l.x+15)),corte=dir.length?Math.min(...dir.map(l=>l.x))-(pronta?20:60):1e9;
 const B=[];let id=0;const caixa=(L,k,c)=>{const b={id:++id,k,t:L.map(l=>parte(l.t).r).join(' ').replace(/\s+/g,' ').trim(),c};if(L.some(l=>l.s))b.s=1;b.de=[Math.min(...L.map(l=>l.x)),Math.min(...L.map(l=>l.y)),Math.max(...L.map(l=>l.x+l.w)),Math.max(...L.map(l=>l.y))];B.push(b);return b};
 if(tit){const L=pronta?T.filter(l=>l.b==tit.b):[tit],b=caixa(L,'',0);b.tit=1;T=T.filter(l=>!L.includes(l))}
 for(const c of[0,1]){const A=T.filter(l=>(l.x>=corte)==!!c),K=C.filter(l=>(l.x>=corte)==!!c),feito=new Set();
  if(pronta){for(const l of A){if(feito.has(l))continue;const L=A.filter(o=>o.b==l.b);L.forEach(o=>feito.add(o));caixa(L,parte(l.t).k,c)}continue}
  const so=l=>parte(l.t).k&&!parte(l.t).r,G=[];let u=null;
  for(const l of A){if(feito.has(l))continue;const ch=K.find(z=>!feito.has(z)&&l.y>=z.y-14&&l.y<=z.y2+14);
   if(ch){feito.add(ch);const g=A.filter(o=>!feito.has(o)&&o.y>=ch.y-14&&o.y<=ch.y2+14);g.forEach(o=>feito.add(o));const t=g.filter(o=>!so(o)),m=g.find(o=>so(o))||t.find(o=>parte(o.t).k);if(t.length)G.push(u={L:t,k:m?parte(m.t).k:'',x:null,y:0});continue}
   feito.add(l);const p=parte(l.t);if(so(l)){G.push(u={L:[],k:p.k,x:l.x,y:l.y});continue}
   if(u&&!u.L.length&&!p.k&&Math.abs(l.y-u.y)<h*.6){u.L.push(l);u.y=l.y;continue}
   // continuação: sem marcador, mais para dentro, logo abaixo, e a ideia de cima ainda não terminou em ponto
   if(u&&u.L.length&&u.x!=null&&!p.k&&!l.s&&!/^[A-ZÀ-Ý]/.test(l.t)&&l.x>u.x+8&&l.y-u.y>12&&l.y-u.y<h*1.7&&!/[.!?;:]$/.test(u.L[u.L.length-1].t.replace(/\s*\[\?\]$/,''))){u.L.push(l);u.y=l.y;continue}
   G.push(u={L:[l],k:p.k,x:p.k?l.x:null,y:l.y})}
  for(const g of G)if(g.L.length)caixa(g.L,g.k,c)}
 const e=v=>v/1000*PW;for(const b of B)b.de=b.de.map((v,i)=>v/1000*(i%2?PH:PW));
 if(tit)B[0].x=e(tit.x+tit.w/2);return{col:dir.length?2:1,top:Math.min(100,Math.max(44,y0.y/1000*PH)),h:h/1000*PH,f,x:Math.min(96,Math.max(42,e(x0))),B}}
// quebra o texto da ideia na largura da coluna, sem separar a palavra da marca de dúvida
const quebra=(t,larg)=>{const o=[];let a='';for(const w of t.match(/\S+(?:\s+\[\?\])?/g)||[]){const n=a?a+' '+w:w;if(a&&Folha.larg(n,1)>larg){o.push(a);a=w}else a=n}if(a)o.push(a);return o};
// põe as caixas na folha: colunas alinhadas, mesma letra e mesmo espaço; se não couber, aproxima e depois diminui
function arruma(g,PW,PH){const vao=20,xs=g.col==2?[44,0]:[g.x],W=g.col==2?(PW-44-30-vao)/2:PW-g.x-30;if(g.col==2)xs[1]=44+W+vao;let r;
 const poe=(f,passo)=>{const L=[],X=[],y=[0,0],lh=f*1.32;let fim=0;const uma=(b,x,y,w)=>{const k=b.k?f*.95:0,q=quebra(b.t,(w-k)/f);if(!q.length)q.push('');q.forEach((t,i)=>{if(t)L.push({x:x+(i?k:0),y:y+i*lh,w:Folha.larg(t.replace(/\s*\[\?\]/g,''),f)+(i?0:k),t:(!i&&b.k?b.k+' ':'')+t,id:b.id,...(b.s?{s:1}:{})})});const h=(q.length-1)*lh;fim=Math.max(fim,y+h);X.push({id:b.id,c:b.c,x:x-7,y:y-Math.min(passo*.5,f*.95),w:w+10,h:h+Math.min(passo,f*1.9),ax:x,ay:y});return h};
  let t0=g.top;for(const b of g.B.filter(b=>b.tit)){const w=Math.min(PW-80,Folha.larg(b.t.replace(/\s*\[\?\]/g,''),f)+4),x=Math.max(40,Math.min(PW-30-w,(b.x||PW/2)-w/2));t0+=uma(b,x,t0,w)+Math.max(passo*1.1,f*2)}y[0]=y[1]=t0;
  for(const b of g.B)if(!b.tit){const c=g.col==2?b.c:0;y[c]+=uma(b,xs[c],y[c],W)+passo}
  return{L,X,f,passo,fim,xs,W,y}};
 const p0=Math.min(2.5,Math.max(1.7,g.h/g.f));for(let f=g.f;;f*=.94){for(const p of[p0,2,1.7,1.5])if(p<=p0+.01){r=poe(f,f*p);if(r.fim<=PH*.968)return r}if(f<6)return r}}
// todas as folhas em linhas para guardar; "b" diz quais linhas formam a mesma ideia
function linhas(P,dim){const o=[];for(const g of P){const[w,h]=dim(g.p),r=arruma(g,w,h),n=new Map(g.B.map((b,i)=>[b.id,i+1]));for(const l of r.L)o.push({p:g.p,x:Math.round(l.x/w*1000),y:Math.min(1000,Math.round(l.y/h*1000)),w:Math.round(l.w/w*1000),t:l.t,...(l.s?{s:1}:{}),b:n.get(l.id)})}return o}
function abre({folha,riscos,deitada,rascunho,guarda,salva,fecha,modo='org'}){
 const dim=p=>deitada(p-1)?[841.89,595.28]:[595.28,841.89],np=Math.max(1,...folha.map(l=>+l.p||1),...riscos.map(r=>+r.p||1)),daFolha=p=>folha.filter(l=>(+l.p||1)==p);
 const base={org:folha.length>0&&folha.every(l=>l.b),P:Array.from({length:np},(_,k)=>({p:k+1,...blocos(daFolha(k+1),...dim(k+1))})),R:riscos.map(r=>({...r}))};
 const limpa=L=>L.map(({n,...l})=>l),cru=limpa(folha),iniR=JSON.stringify(base.R);let E=rascunho?JSON.parse(rascunho):JSON.parse(JSON.stringify(base)),ini=JSON.stringify(base);
 let tool='caneta',cor=0,luz=0,zoom=1,pilha=[],caneta=false,sel=0;
 const antes=()=>{pilha.push(JSON.stringify(E));if(pilha.length>80)pilha.shift()},mudou=()=>{const s=JSON.stringify(E);guarda(s==ini?'':s);botoes()};
 const acha=id=>{for(const g of E.P){const b=g.B.find(b=>b.id==id);if(b)return[g,b]}return[]};
 // os rabiscos acompanham a caixa em que estão
 const lugares=X=>X.P.flatMap(g=>{const[w,h]=dim(g.p);if(!X.org)return g.B.filter(b=>b.de).map(b=>({id:b.id,p:g.p,x:b.de[0]-8,y:b.de[1]-14,w:b.de[2]-b.de[0]+16,h:b.de[3]-b.de[1]+28,ax:b.de[0],ay:b.de[1]}));return arruma(g,w,h).X.map(q=>({...q,p:g.p}))});
 const leva=(X,Y)=>{if(!X.R.length)return X.R;const A=lugares(X),D=new Map(lugares(Y).map(q=>[q.id,q]));return X.R.map(r=>{const Q=r.k=='t'?[[r.x/4,r.y/4-5],[r.x/4+Folha.larg(r.t,15),r.y/4-5]]:Folha.solta(r),mx=(Math.min(...Q.map(p=>p[0]))+Math.max(...Q.map(p=>p[0])))/2,my=(Math.min(...Q.map(p=>p[1]))+Math.max(...Q.map(p=>p[1])))/2;let m=null,md=26;for(const a of A){if(a.p!=r.p)continue;const d=Math.hypot(Math.max(a.x-mx,0,mx-a.x-a.w),Math.max(a.y-my,0,my-a.y-a.h));if(d<md){md=d;m=a}}const n=m&&D.get(m.id);if(!n)return r;const[w,h]=dim(n.p);return{...r,p:n.p,x:Math.round(Math.min(w*4,Math.max(0,r.x+(n.ax-m.ax)*4))),y:Math.round(Math.min(h*4,Math.max(0,r.y+(n.ay-m.ay)*4)))}})};
 // toda mudança de ordem passa por aqui: guarda para desfazer, muda e leva os rabiscos junto
 const muda=f=>{antes();const X=JSON.parse(JSON.stringify(E));f();E.R=leva(X,E);mudou();tela()};
 const novoId=()=>Math.max(0,...E.P.flatMap(g=>g.B.map(b=>b.id)))+1;
 const d=document.createElement('div');d.id='ed';d.setAttribute('role','dialog');d.setAttribute('aria-modal','true');d.setAttribute('aria-label','Folha digitada');
 d.innerHTML=`<header><button class="btn" data-e="sai">Cancelar</button><div class="vista" role="group" aria-label="O que fazer"><button data-modo="org">Organizar</button><button data-modo="ris">Rabiscar</button></div><button class="btn main" data-e="ok">Salvar</button></header><div class="ed-b"></div><div class="ed-f"></div><footer></footer>`;
 document.body.append(d);document.documentElement.classList.add('preso');const q=s=>d.querySelector(s),barra=q('.ed-b'),area=q('.ed-f'),pe=q('footer');
 const agora=()=>E.org?linhas(E.P,dim):cru,folhas=()=>{const L=agora();return E.P.map(g=>({p:g.p,F:Folha.risca(Folha.monta(L.filter(l=>(+l.p||1)==g.p),deitada(g.p-1)),E.R.filter(r=>r.p==g.p))}))};
 const pinta=()=>{const x=area.scrollLeft,y=area.scrollTop;area.innerHTML=`<div class="ed-z" style="width:${zoom*100}%">${folhas().map(x=>`<div class="ed-p" data-p="${x.p}">${Folha.svg(x.F,'Folha digitada '+x.p)}${modo=='org'?caixas(x.p):''}</div>`).join('')}</div>`;area.scrollLeft=x;area.scrollTop=y};
 const caixas=p=>{const g=E.P[p-1],[w,h]=dim(p),r=arruma(g,w,h),n=v=>v.toFixed(2)+'%';return(g.col==2?`<i class="meio" style="left:${n((r.xs[1]-13)/w*100)}"></i>`:'')+r.X.map(q=>{const b=g.B.find(b=>b.id==q.id);return`<div class="bx${sel==q.id?' sel':''}${ar&&ar.id==q.id&&ar.vai?' cai':''}" tabindex="0" role="button" data-bx="${q.id}" aria-label="${esc(b.t||'Item vazio')}. Setas mudam de lugar, Enter edita" style="left:${n(q.x/w*100)};top:${n(q.y/h*100)};width:${n(q.w/w*100)};height:${n(q.h/h*100)}"></div>`}).join('')};
 const seg=(L,v,at)=>`<div class="vista" role="group">${L.map(([k,t,a])=>`<button data-${at}="${k}" aria-pressed="${k==v}"${a?` aria-label="${a}"`:''}>${t}</button>`).join('')}</div>`;
 const comum=()=>E.P.flatMap(g=>g.B.filter(b=>!b.tit&&!(b.s&&!b.k))),tudoCaixa=()=>{const c=comum();return c.length&&c.every(b=>/\[/.test(b.k))};
 const topo=()=>{barra.hidden=modo!='org';if(modo=='org')barra.innerHTML=seg([[1,'1 coluna'],[2,'2 colunas']],E.P.some(g=>g.col==2)?2:1,'col')+`<button class="btn" data-e="caixas">${tudoCaixa()?'Tirar caixinhas':'Caixinha em tudo'}</button><button class="btn" data-e="feitos">Feitos para o fim</button><button class="btn" data-e="novo">${i('mais')}Item</button>`};
 const NOME=[['','Sem'],['•','•','Bolinha'],['[ ]','<i class="cx"></i>','Caixinha vazia'],['[x]','<i class="cx sim"></i>','Caixinha com visto']];
 const rodape=()=>{const b=modo=='org'&&acha(sel)[1];d.classList.toggle('tem',!!b);
  pe.innerHTML=modo=='org'?(b?`<div class="ed-s"><textarea class="txt" id="ed-x" rows="2" maxlength="400" aria-label="Texto da ideia" placeholder="Escreva a ideia">${esc(b.t)}</textarea><div class="row">${seg(NOME,b.k=='✓'?'[x]':b.k=='-'?'•':b.k,'mk')}<button class="btn" data-e="solta">Fechar</button><button class="btn" data-e="divide">Dividir no cursor</button><button class="btn" data-e="junta">Juntar à de cima</button><button class="btn" data-e="some">Tirar</button></div></div>`:`<button class="btn" data-e="desfaz">${i('volta')}Desfazer</button><span class="note">Arraste a ideia para onde quiser. Toque nela para editar.</span>`):`<div class="fer" role="group" aria-label="Ferramenta">${[['caneta','Fina'],['grossa','Grossa'],['luz','Marca-texto'],['borracha','Borracha'],['texto','Texto']].map(([k,t])=>`<button data-tool="${k}" aria-pressed="${tool==k}">${i(k)}${t}</button>`).join('')}</div>${tool=='texto'?'<input class="txt" id="ed-t" placeholder="Digite aqui e toque na folha" aria-label="Texto para pôr na folha" maxlength="200" autocomplete="off">':''}<div class="fer2">${tool=='borracha'?'<span class="note">Passe sobre o risco para apagar.</span>':(tool=='luz'?LUZ:CORES).map(([n,c],k)=>`<button class="cor" data-cor="${k}" style="--c:${c}" aria-label="${n}" aria-pressed="${(tool=='luz'?luz:cor)==k}"></button>`).join('')}<span class="abre"></span><button class="btn" data-e="menos" aria-label="Diminuir">${i('menos')}</button><button class="btn" data-e="mais" aria-label="Ampliar">${i('mais')}</button><button class="btn" data-e="desfaz" aria-label="Desfazer">${i('volta')}</button></div>`;botoes()};
 const botoes=()=>{d.querySelectorAll('[data-e=desfaz]').forEach(b=>b.disabled=!pilha.length)};
 const tela=()=>{topo();pinta();rodape()};
 // ao entrar em Organizar, as ideias já aparecem alinhadas
 const tudo=()=>{d.dataset.modo=modo;d.querySelectorAll('header [data-modo]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.modo==modo));sel=0;if(modo=='org'&&!E.org){const X=JSON.parse(JSON.stringify(E));E.org=true;E.R=leva(X,E);if(!pilha.length&&!rascunho)ini=JSON.stringify(E)}tela()};
 const sair=()=>{removeEventListener('resize',pinta);document.documentElement.classList.remove('preso');if(ar&&ar.el)ar.el.remove();d.remove()};
 const zoomPara=(z,cx=area.clientWidth/2,cy=area.clientHeight/2)=>{z=Math.min(4,Math.max(1,z));const x=(area.scrollLeft+cx)/zoom,y=(area.scrollTop+cy)/zoom;zoom=z;area.firstChild.style.width=z*100+'%';area.scrollLeft=x*z-cx;area.scrollTop=y*z-cy};
 const aviso=t=>{const n=q('#ed-x');let a=q('.ed-s .note');if(!a){a=document.createElement('p');a.className='note';n.after(a)}a.textContent=t;n.focus()};
 const escolhe=id=>{sel=id;pinta();rodape()};
 d.addEventListener('click',async e=>{const x=e.target.closest('button');if(!x)return;const k=x.dataset;e.stopPropagation();
  if(k.modo){modo=k.modo;tudo()}else if(k.tool){tool=k.tool;rodape();if(tool=='texto')q('#ed-t').focus()}else if(k.cor){tool=='luz'?luz=+k.cor:cor=+k.cor;const t=q('#ed-t')&&q('#ed-t').value;rodape();if(t)q('#ed-t').value=t}
  else if(k.col){const c=+k.col;if(E.P.every(g=>g.col==c))return;muda(()=>{for(const g of E.P){if(g.col==c)continue;g.col=c;const S=g.B.filter(b=>!b.tit);if(c==1){g.B=[...g.B.filter(b=>b.tit),...S.filter(b=>!b.c),...S.filter(b=>b.c)];g.B.forEach(b=>b.c=0)}else S.forEach((b,n)=>b.c=n<Math.ceil(S.length/2)?0:1)}})}
  else if('mk'in k){const[,b]=acha(sel);if(b)muda(()=>b.k=k.mk)}
  else if(k.e=='some'){const[g,b]=acha(sel);if(b)muda(()=>{g.B=g.B.filter(z=>z!=b);sel=0})}
  else if(k.e=='solta')escolhe(0);
  else if(k.e=='divide'){const[g,b]=acha(sel),n=q('#ed-x').selectionStart,A=b.t.slice(0,n).trim(),Z=b.t.slice(n).trim();if(!A||!Z)return aviso('Toque no texto, no ponto em que a ideia deve ser dividida, e clique de novo.');muda(()=>{const nv={id:novoId(),k:b.k=='[x]'?'[x]':b.k,t:Z,c:b.c};b.t=A;g.B.splice(g.B.indexOf(b)+1,0,nv)})}
  else if(k.e=='junta'){const[g,b]=acha(sel),A=g.B.slice(0,g.B.indexOf(b)).filter(z=>z.c==b.c&&!z.tit).pop();if(!A||b.tit)return aviso('Não há ideia acima desta na coluna.');muda(()=>{A.t=(A.t+' '+b.t).trim();g.B=g.B.filter(z=>z!=b);sel=A.id})}
  else if(k.e=='desfaz'){if(!pilha.length)return;E=JSON.parse(pilha.pop());if(modo=='org'&&!E.org)E.org=true;if(!acha(sel)[1])sel=0;mudou();tela()}
  else if(k.e=='novo'){const[g0,b0]=acha(sel),g=g0||E.P[E.P.length-1],u=b0&&!b0.tit?b0:g.B.filter(b=>!b.tit&&!b.c).pop(),id=novoId();muda(()=>{g.B.splice(u?g.B.indexOf(u)+1:g.B.length,0,{id,k:u?(u.k=='[x]'||u.k=='✓'?'[ ]':u.k):'•',t:'',c:u?u.c:0});sel=id});q('.bx.sel').scrollIntoView({block:'nearest'});q('#ed-x').focus()}
  else if(k.e=='caixas'){const t=tudoCaixa();muda(()=>comum().forEach(b=>b.k=t?(b.k=='[x]'?'✓':'•'):/x|✓/.test(b.k)?'[x]':'[ ]'))}
  else if(k.e=='feitos')muda(()=>{for(const g of E.P){const f=b=>/x|✓/.test(b.k);g.B=[...g.B.filter(b=>!f(b)),...g.B.filter(f)]}});
  else if(k.e=='mais'||k.e=='menos')zoomPara(zoom*(k.e=='mais'?1.4:1/1.4));
  else if(k.e=='sai'){if(JSON.stringify(E)!=ini&&!k.sure){k.sure=1;x.textContent='Descartar?';x.classList.add('risk');setTimeout(()=>{delete k.sure;x.textContent='Cancelar';x.classList.remove('risk')},4000);return}guarda('');sair();fecha()}
  else if(k.e=='ok'){const L=agora(),m={};if(JSON.stringify(L)!=JSON.stringify(cru))m.folha=L;if(JSON.stringify(E.R)!=iniR)m.riscos=E.R;if(JSON.stringify(E.R).length>45000){x.textContent='Rabiscos demais';setTimeout(()=>x.textContent='Salvar',3000);return}
   if(!Object.keys(m).length){guarda('');sair();return fecha()}x.disabled=true;x.textContent='Salvando';try{await salva(m);guarda('');sair();fecha(1)}catch(z){x.disabled=false;x.textContent="Salvar"}}});
 // texto da ideia escolhida
 let txt=0;d.addEventListener('focusin',e=>{if(e.target.id=='ed-x')txt=0});
 d.addEventListener('input',e=>{if(e.target.id!='ed-x')return;const[,b]=acha(sel);if(!b)return;if(!txt){antes();txt=1}const X=JSON.parse(JSON.stringify(E));b.t=e.target.value.replace(/\s+/g,' ').trimStart();E.R=leva(X,E);mudou();pinta()});
 // leva a caixa para outro lugar: folha, coluna e posição entre as outras
 const poe=(id,p,c,n)=>{const[g,b]=acha(id),t=E.P[p-1];g.B=g.B.filter(z=>z!=b);delete b.tit;b.c=t.col==2?c:0;const V=t.B.filter(z=>!z.tit&&(t.col==1||z.c==b.c)),a=V[n];t.B.splice(a?t.B.indexOf(a):t.B.length,0,b)};
 d.addEventListener('keydown',e=>{e.stopPropagation();const x=e.target.dataset&&e.target.dataset.bx;
  if(x&&e.key=='Enter'){e.preventDefault();escolhe(+x);q('#ed-x').focus()}
  else if(x&&/^Arrow/.test(e.key)){e.preventDefault();const[g,b]=acha(x),V=g.B.filter(z=>!z.tit&&z.c==b.c),n=V.indexOf(b),lado=/Left|Right/.test(e.key);if(b.tit)return;let c=b.c,m=n+(e.key=='ArrowUp'?-1:1);if(lado){c=e.key=='ArrowRight'?1:0;if(g.col!=2||c==b.c)return;m=n}if(m<0||(!lado&&m>=V.length))return;muda(()=>poe(+x,g.p,c,m));q(`[data-bx="${x}"]`).focus()}
  else if(e.target.id=='ed-x'&&e.key=='Enter'){e.preventDefault();e.target.blur();escolhe(0)}
  if(e.key=='Tab'){const f=[...d.querySelectorAll('button:not(:disabled),input,textarea,[tabindex]')].filter(z=>z.offsetParent),a=f[0],z=f[f.length-1];if(e.shiftKey&&document.activeElement==a){e.preventDefault();z.focus()}else if(!e.shiftKey&&document.activeElement==z){e.preventDefault();a.focus()}}});
 // arrastar na folha: a caixa segue o dedo e as outras abrem espaço
 let ar=null;const larga=()=>{if(ar&&ar.el)ar.el.remove();ar=null};
 const alvo=()=>{const F=[...area.querySelectorAll('.ed-p')];let f=F[0],md=1e9;for(const z of F){const r=z.getBoundingClientRect(),k=Math.max(r.top-ar.Y,0,ar.Y-r.bottom);if(k<md){md=k;f=z}}const p=+f.dataset.p,[w,h]=dim(p),r=f.getBoundingClientRect(),y=(ar.Y-ar.dy-r.top)/r.height*h,x=(ar.X-r.left)/r.width*w,g=ar.S[p-1],c=g.col==2&&x>g.r.xs[1]-10?1:0,V=g.r.X.filter(q=>!g.tit.has(q.id)&&(g.col==1||q.c==c));return[p,c,V.filter(q=>q.y+q.h/2<y).length]};
 const comeca=()=>{const el=area.querySelector(`[data-bx="${ar.id}"]`),r=el.getBoundingClientRect(),s=el.closest('.ed-p').querySelector('svg'),v=s.viewBox.baseVal,R=s.getBoundingClientRect(),z=v.width/R.width,g=document.createElement('div');g.className='voa2';g.style.cssText=`left:${r.left}px;top:${r.top}px;width:${r.width}px;height:${r.height}px`;const c=s.cloneNode(true);c.setAttribute('viewBox',`${(r.left-R.left)*z} ${(r.top-R.top)*z} ${r.width*z} ${r.height*z}`);c.removeAttribute('class');g.append(c);d.append(g);ar.el=g;ar.vai=1;ar.antes=JSON.stringify(E);ar.dy=ar.y-(r.top+r.height/2);sel=0;rodape();
  ar.S=E.P.map(g=>{const s={...g,B:g.B.filter(b=>b.id!=ar.id)};return{col:g.col,tit:new Set(s.B.filter(b=>b.tit).map(b=>b.id)),r:arruma(s,...dim(g.p))}});const rola=()=>{if(!ar)return;const r=area.getBoundingClientRect(),v=ar.Y<r.top+26?-7:ar.Y>r.bottom-26?7:0;if(v){area.scrollTop+=v;segue()}requestAnimationFrame(rola)};rola()};
 const segue=()=>{ar.el.style.transform=`translate(${ar.X-ar.x}px,${ar.Y-ar.y}px) scale(1.03)`;const t=alvo(),s=t.join();if(s==ar.t)return;ar.t=s;const X=JSON.parse(ar.antes);E=JSON.parse(ar.antes);poe(ar.id,...t);E.R=leva(X,E);pinta()};
 area.addEventListener('pointerdown',e=>{if(modo!='org'||e.button)return;if(e.pointerType=='touch')dedos.set(e.pointerId,[e.clientX,e.clientY]);if(dedos.size==2){if(ar&&ar.vai){E=JSON.parse(ar.antes);larga();tela()}ar=null;const[a,b]=[...dedos.values()],r=area.getBoundingClientRect();pin={d:Math.hypot(a[0]-b[0],a[1]-b[1]),z:zoom,x:(a[0]+b[0])/2-r.left,y:(a[1]+b[1])/2-r.top};return}
  const x=e.target.closest('.bx');if(!x||ar||pin){if(!x&&sel)escolhe(0);return}ar={id:+x.dataset.bx,pid:e.pointerId,x:e.clientX,y:e.clientY,X:e.clientX,Y:e.clientY};try{area.setPointerCapture(e.pointerId)}catch(_){}});
 area.addEventListener('pointermove',e=>{if(modo!='org'||!ar||e.pointerId!=ar.pid||pin)return;ar.X=e.clientX;ar.Y=e.clientY;if(!ar.vai){if(Math.hypot(ar.X-ar.x,ar.Y-ar.y)<6)return;comeca()}segue()});
 for(const t of['pointerup','pointercancel'])area.addEventListener(t,e=>{if(modo!='org'||!ar||e.pointerId!=ar.pid)return;const a=ar;larga();if(a.vai){if(t=='pointercancel')E=JSON.parse(a.antes);else if(JSON.stringify(E)!=a.antes){pilha.push(a.antes);mudou()}tela();return}if(t!='pointerup')return;
  // toque: na caixinha põe ou tira o visto; no resto, abre para editar
  const[g,b]=acha(a.id),r=area.querySelector(`[data-bx="${a.id}"]`).getBoundingClientRect(),R=area.querySelector(`[data-p="${g.p}"]`).getBoundingClientRect(),w=dim(g.p)[0],f=arruma(g,...dim(g.p)).f;if(/\[/.test(b.k)&&(a.x-r.left)/R.width*w<7+f*1.3)muda(()=>b.k=b.k=='[x]'?'[ ]':'[x]');else escolhe(a.id)});
 // caneta, marca-texto, borracha e texto; dois dedos movem e ampliam
 const dedos=new Map();let tr=null,pin=null,apaga=0;const ponto=(e,s)=>{const r=s.getBoundingClientRect(),v=s.viewBox.baseVal;return[Math.min(v.width,Math.max(0,(e.clientX-r.left)/r.width*v.width)),Math.min(v.height,Math.max(0,(e.clientY-r.top)/r.height*v.height))]};
 const NS='http://www.w3.org/2000/svg',borra=(e)=>{const s=tr.s,[x,y]=ponto(e,s),n=E.R.length,raio=7/Math.sqrt(zoom);const[u,v]=tr.ult||[x,y],k=Math.max(1,Math.ceil(Math.hypot(x-u,y-v)/raio));tr.ult=[x,y];const R=E.R.filter(r=>{if(r.p==tr.p)for(let i=1;i<=k;i++)if(Folha.toca(r,u+(x-u)*i/k,v+(y-v)*i/k,raio))return false;return true});if(R.length!=n){if(!apaga){antes();apaga=1}E.R=R;const z=folhas().find(f=>f.p==tr.p),o=document.createElement('div');o.innerHTML=Folha.svg(z.F,'Folha digitada '+z.p);tr.s.replaceChildren(...o.firstChild.childNodes)}};
 area.addEventListener('pointerdown',e=>{if(modo!='ris'||e.button)return;const s=e.target.closest('.dig');if(e.pointerType=='pen')caneta=true;if(e.pointerType=='touch')dedos.set(e.pointerId,[e.clientX,e.clientY]);
  if(dedos.size==2){if(tr&&tr.el)tr.el.remove();tr=null;const[a,b]=[...dedos.values()],r=area.getBoundingClientRect();pin={d:Math.hypot(a[0]-b[0],a[1]-b[1]),z:zoom,x:(a[0]+b[0])/2-r.left,y:(a[1]+b[1])/2-r.top};return}
  if(dedos.size>2||pin)return;if(e.pointerType=='touch'&&caneta){pin={um:1,x:e.clientX,y:e.clientY};return}if(!s)return;
  e.preventDefault();const p=+s.closest('.ed-p').dataset.p;if(tool=='texto'){tr={s,p,id:e.pointerId,at:ponto(e,s)};return}
  s.setPointerCapture(e.pointerId);apaga=0;tr={s,p,id:e.pointerId,pts:[ponto(e,s)]};if(tool=='borracha')return borra(e);const m=tool=='luz',el=document.createElementNS(NS,'path');el.setAttribute('fill','none');el.setAttribute('stroke',m?LUZ[luz][1]:CORES[cor][1]);el.setAttribute('stroke-width',m?13:tool=='grossa'?2.8:1.3);el.setAttribute('stroke-linecap','round');el.setAttribute('stroke-linejoin','round');if(m)el.style.mixBlendMode='multiply';el.setAttribute('d',Folha.curva(tr.pts));s.append(tr.el=el)});
 area.addEventListener('pointermove',e=>{if(dedos.has(e.pointerId))dedos.set(e.pointerId,[e.clientX,e.clientY]);
  if(pin){if(pin.um){area.scrollLeft-=e.clientX-pin.x;area.scrollTop-=e.clientY-pin.y;pin.x=e.clientX;pin.y=e.clientY}else if(dedos.size==2){const[a,b]=[...dedos.values()],r=area.getBoundingClientRect(),x=(a[0]+b[0])/2-r.left,y=(a[1]+b[1])/2-r.top;area.scrollLeft-=x-pin.x;area.scrollTop-=y-pin.y;pin.x=x;pin.y=y;zoomPara(pin.z*Math.hypot(a[0]-b[0],a[1]-b[1])/pin.d,x,y)}return}
  if(!tr||e.pointerId!=tr.id||!tr.pts)return;if(tool=='borracha')return borra(e);const l=e.getCoalescedEvents?e.getCoalescedEvents():[];for(const c of l.length?l:[e])tr.pts.push(ponto(c,tr.s));tr.el.setAttribute('d',Folha.curva(tr.pts))});
 for(const t of['pointerup','pointercancel'])area.addEventListener(t,e=>{dedos.delete(e.pointerId);if(pin){if(!dedos.size)pin=null;return}if(!tr||e.pointerId!=tr.id)return;const z=tr;tr=null;
  if(z.at){if(t!='pointerup')return;const c=q('#ed-t'),v=c.value.trim();if(!v){c.focus();return}antes();E.R.push({p:z.p,k:'t',c:cor,x:Math.round(z.at[0]*4),y:Math.round((z.at[1]+4)*4),t:v});c.value='';mudou();pinta();return}
  if(tool=='borracha'){if(apaga)mudou();return}if(t=='pointercancel'){z.el.remove();return}antes();E.R.push({p:z.p,k:tool=='luz'?'m':tool=='grossa'?'g':'c',c:tool=='luz'?luz:cor,...Folha.grava(z.pts)});mudou();pinta()});
 addEventListener('resize',pinta);tudo();q(`header [data-modo=${modo}]`).focus();return{sair}}
return{abre,blocos,linhas,arruma,CORES,LUZ}})();

// Ajuste das bordas em tela cheia: arrasta canto ou lado inteiro, com lupa
const Bordas=(()=>{
const lim=v=>Math.min(1,Math.max(0,v)),NOME=['Canto de cima, à esquerda','Canto de cima, à direita','Canto de baixo, à direita','Canto de baixo, à esquerda'],LADO=['Lado de cima','Lado direito','Lado de baixo','Lado esquerdo'];
// os quatro cantos precisam formar uma folha: sem cruzar nem virar um risco
const boa=Q=>Q.every((b,i)=>{const a=Q[(i+3)%4],c=Q[(i+1)%4];return(b[0]-a[0])*(c[1]-b[1])-(b[1]-a[1])*(c[0]-b[0])>.004});
// lado: 0 cima e 2 baixo andam na vertical; 1 direita e 3 esquerda, na horizontal
function move(Q,alvo,dx,dy){const N=Q.map(p=>[...p]);if(alvo<4)N[alvo]=[lim(Q[alvo][0]+dx),lim(Q[alvo][1]+dy)];else{const i=alvo-4,j=(i+1)%4,e=i%2?0:1,v=e?dy:dx,mn=-Math.min(Q[i][e],Q[j][e]),mx=1-Math.max(Q[i][e],Q[j][e]),d=Math.min(mx,Math.max(mn,v));N[i][e]+=d;N[j][e]+=d}return N}
// o que o dedo pegou: perto da quina é canto; perto da linha é o lado
function acha(P,x,y){const L=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]);let c=0,dc=1e9,l=0,dl=1e9;P.forEach((p,i)=>{const d=L(p,[x,y]);if(d<dc){dc=d;c=i}const q=P[(i+1)%4],n=L(p,q)||1,t=lim(((x-p[0])*(q[0]-p[0])+(y-p[1])*(q[1]-p[1]))/n/n),e=L([p[0]+t*(q[0]-p[0]),p[1]+t*(q[1]-p[1])],[x,y]);if(e<dl){dl=e;l=i}});
 const raio=Math.min(52,.3*Math.min(L(P[c],P[(c+1)%4]),L(P[c],P[(c+3)%4])));return dc<=raio?c:dl<=44?4+l:dc<=90?c:-1}
function abre({src,quad,detecta,pronto}){let Q=quad.map(p=>[...p]),w=1,h=1,pega=null,some;const d=document.createElement('div');d.id='ed';d.className='bd';d.setAttribute('role','dialog');d.setAttribute('aria-label','Ajustar bordas');
 d.innerHTML=`<header><button class="btn" data-e="sai">Cancelar</button><b>Ajustar bordas</b><button class="btn main" data-e="ok">Pronto</button></header><div class="bd-c"><div class="bd-f"><svg aria-hidden="true"><path class="fora" fill-rule="evenodd"/><polygon/></svg>${LADO.map((n,i)=>`<button class="bd-l" data-a="${4+i}" aria-label="${n}, use as setas para mover"><i></i></button>`).join('')}${NOME.map((n,i)=>`<button class="bd-q" data-a="${i}" aria-label="${n}, use as setas para mover"></button>`).join('')}</div><canvas class="lupa" hidden></canvas></div><footer><p class="note">Arraste um canto ou um lado inteiro.</p><button class="btn" data-e="acha">Achar bordas</button><button class="btn" data-e="tudo">Foto inteira</button></footer>`;
 document.body.append(d);document.documentElement.classList.add('preso');const q=s=>d.querySelector(s),area=q('.bd-c'),f=q('.bd-f'),lupa=q('.lupa');let foto=null;
 const px=()=>Q.map(p=>[p[0]*w,p[1]*h]);
 function pinta(){const P=px(),t=P.map(p=>p.join()).join(' ');q('polygon').setAttribute('points',t);q('.fora').setAttribute('d',`M0 0H${w}V${h}H0ZM${P.map(p=>p.join(' ')).join('L')}Z`);
  d.querySelectorAll('[data-a]').forEach(b=>{const a=+b.dataset.a;let x,y;if(a<4)[x,y]=P[a];else{const u=P[a-4],v=P[(a-3)%4];x=(u[0]+v[0])/2;y=(u[1]+v[1])/2;b.firstChild.style.transform=`rotate(${Math.atan2(v[1]-u[1],v[0]-u[0])}rad)`}b.style.left=x+'px';b.style.top=y+'px';b.classList.toggle('pega',!!pega&&pega.a==a)})}
 function mede(){if(!d.isConnected)return removeEventListener('resize',mede);const r=area.getBoundingClientRect(),k=Math.min((r.width-52)/src.width,(r.height-52)/src.height);w=Math.round(src.width*k);h=Math.round(src.height*k);f.style.width=w+'px';f.style.height=h+'px';q('svg').setAttribute('viewBox',`0 0 ${w} ${h}`);if(foto)foto.remove();foto=Scan.shrink(src,Math.max(w,h)*Math.min(3,devicePixelRatio||1));foto.className='bd-i';f.prepend(foto);pinta()}
 // lupa: mostra a foto original ampliada no ponto exato, do lado contrário ao do dedo
 function amplia(a,X,Y){const T=152,z=Math.min(3,devicePixelRatio||1),g=3.2,P=px(),r=area.getBoundingClientRect(),o=f.getBoundingClientRect();let c;if(a<4)c=P[a];else{const u=P[a-4],v=P[(a-3)%4],e=a%2?1:0,m=X==null?.5:lim(((e?Y-o.top:X-o.left)-u[e])/((v[e]-u[e])||1));c=[u[0]+m*(v[0]-u[0]),u[1]+m*(v[1]-u[1])]}
  lupa.width=lupa.height=T*z;const x=lupa.getContext('2d'),s=src.width/w,l=T/g*s;x.fillStyle='#17181d';x.fillRect(0,0,T*z,T*z);x.imageSmoothingQuality='high';x.drawImage(src,c[0]*s-l/2,c[1]*s-l/2,l,l,0,0,T*z,T*z);
  x.scale(z,z);x.lineWidth=2;x.strokeStyle='#ffd23f';x.beginPath();P.forEach((p,i)=>x[i?'lineTo':'moveTo']((p[0]-c[0])*g+T/2,(p[1]-c[1])*g+T/2));x.closePath();x.stroke();for(const[k,e]of[['#000a',3.5],['#fff',1.5]]){x.strokeStyle=k;x.lineWidth=e;x.beginPath();for(const[i,j]of[[1,0],[-1,0],[0,1],[0,-1]]){x.moveTo(T/2+i*7,T/2+j*7);x.lineTo(T/2+i*18,T/2+j*18)}x.stroke()}
  lupa.hidden=false;const fx=(X==null?o.left+c[0]:X)-r.left;const largo=r.width>700,fy=(Y==null?o.top+c[1]:Y)-r.top;lupa.style.left=(largo?(fx<r.width/2?fx+70:fx-T-70):fx<r.width/2?r.width-T-10:10)+'px';lupa.style.top=(largo?Math.min(r.height-T-10,Math.max(10,fy-T/2)):10)+'px'}
 const poe=N=>{if(boa(N)){Q=N;return true}};
 area.addEventListener('touchstart',e=>e.preventDefault(),{passive:false});
 area.addEventListener('pointerdown',e=>{if(pega||e.button)return;e.preventDefault();const o=f.getBoundingClientRect(),a=acha(px(),e.clientX-o.left,e.clientY-o.top);if(a<0)return;clearTimeout(some);pega={a,id:e.pointerId,x:e.clientX,y:e.clientY,Q};try{area.setPointerCapture(e.pointerId)}catch(_){}pinta();amplia(a,e.clientX,e.clientY)});
 area.addEventListener('pointermove',e=>{if(!pega||e.pointerId!=pega.id)return;poe(move(pega.Q,pega.a,(e.clientX-pega.x)/w,(e.clientY-pega.y)/h));pinta();amplia(pega.a,e.clientX,e.clientY)});
 for(const t of['pointerup','pointercancel'])area.addEventListener(t,e=>{if(!pega||e.pointerId!=pega.id)return;pega=null;lupa.hidden=true;pinta()});
 d.addEventListener('keydown',e=>{e.stopPropagation();if(e.key=='Escape')return sair();const a=e.target.dataset&&e.target.dataset.a,k={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[e.key];if(a==null||!k)return;e.preventDefault();const n=e.shiftKey?.01:.002;poe(move(Q,+a,k[0]*n,k[1]*n));pinta();amplia(+a);clearTimeout(some);some=setTimeout(()=>lupa.hidden=true,1500)});
 const sair=()=>{removeEventListener('resize',mede);document.documentElement.classList.remove('preso');d.remove()};
 d.addEventListener('click',e=>{const x=e.target.closest('button');if(!x)return;e.stopPropagation();const k=x.dataset.e;if(k=='sai')sair();else if(k=='ok'){const n=Q;sair();pronto(n)}else if(k=='tudo'){Q=[[0,0],[1,0],[1,1],[0,1]];pinta()}else if(k=='acha'){const r=detecta();if(r.ok){Q=r.q.map(p=>[...p]);q('.note').textContent='Bordas achadas. Confira os cantos.'}else q('.note').textContent='Não achei as bordas nesta foto. Arraste os cantos.';pinta()}});
 addEventListener('resize',mede);mede();q('[data-e=ok]').focus({preventScroll:true})}
return{abre,move,acha,boa}})();
{
const $=i=>document.getElementById(i),m=$('m'),esc=x=>String(x==null?'':x).replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const PAGINA='https://renanxcunha.github.io/cadernos/',API=window.API_CADERNOS||'';
// a chave do aparelho chega depois do # (não é enviada ao GitHub) e fica guardada neste aparelho
// guarda neste aparelho o que já foi aberto, para o app abrir na hora, e a fila do que falta enviar
const BD=(()=>{let p;const abre=()=>p=p||new Promise((ok,no)=>{const r=indexedDB.open('cadernos',1);r.onupgradeneeded=()=>r.result.createObjectStore('k');r.onsuccess=()=>ok(r.result);r.onerror=()=>no(r.error)}),
 q=async(m,f)=>{const d=await abre();return new Promise((ok,no)=>{const t=d.transaction('k',m),r=f(t.objectStore('k'));t.oncomplete=()=>ok(r&&r.result);t.onerror=t.onabort=()=>no(t.error)})},F=x=>IDBKeyRange.bound(x,x+'\uffff');
 return{pega:k=>q('readonly',s=>s.get(k)).catch(()=>undefined),poe:(k,v)=>q('readwrite',s=>s.put(v,k)).then(()=>true,()=>false),tira:k=>q('readwrite',s=>s.delete(k)).catch(()=>{}),faixa:x=>q('readonly',s=>s.getAll(F(x))).catch(()=>[]),nomes:x=>q('readonly',s=>s.getAllKeys(F(x))).catch(()=>[]),limpa:tudo=>tudo?q('readwrite',s=>s.clear()).catch(()=>{}):Promise.all(['dados','m:','p:'].map(x=>q('readwrite',s=>s.delete(F(x))).catch(()=>{})))}})();
let chave='';const guarda=k=>{if(!k){D=[];E=[];mini={};cache={};BD.limpa()}chave=k;try{k?localStorage.setItem('cadernos-chave',k):localStorage.removeItem('cadernos-chave')}catch(_){}};
if(API){try{chave=localStorage.getItem('cadernos-chave')||''}catch(_){}}
const daURL=()=>(/^#chave=([0-9a-f]{64})$/.exec(location.hash)||[])[1];
const srv0=(f,...a)=>API?fetch(API,{method:'POST',credentials:'omit',referrerPolicy:'no-referrer',headers:{'Content-Type':'text/plain;charset=utf-8'},body:JSON.stringify({chave,f,a}),signal:AbortSignal.timeout?AbortSignal.timeout(18e4):undefined}).then(r=>{if(!r.ok)throw new Error('o Google não respondeu. Tente de novo.');return r.json()}).then(r=>{if(r.semChave){guarda('');conexao();throw new Error('este aparelho não está conectado.')}if(!r.ok)throw new Error(r.erro);return r.r}):new Promise((ok,no)=>google.script.run.withSuccessHandler(ok).withFailureHandler(no)[f](...a));
// "mut" muda a cada gravação: uma lista pedida antes dela não pode cobrir o que acabou de mudar
let mut=0,gravando=0;const srv=(f,...a)=>{const e=/^(editar|excluir|descartarEntrada|pedirTranscricao)$/.test(f);if(!e&&f!='guardar')return srv0(f,...a);if(e){mut++;gravando++}return srv0(f,...a).finally(()=>{mut++;if(e)gravando--;setTimeout(anota,1500)})};
const anota=()=>{if(chave&&B.length)BD.poe('dados',{cadernos:B,conferir:CF,pacientes:PC,claude:CL,docs:D.filter(d=>!d.pend),entrada:E})};
const P={caneta:'M5 19l1-4L16 5l3 3L9 18zM14 7l3 3',home:'M4 11 12 4l8 7v9h-5v-6H9v6H4z',cam:'M4 8h3l2-3h6l2 3h3v11H4zM12 16.5a3.5 3.5 0 1 0 0-7 3.5 3.5 0 0 0 0 7z',find:'M11 18a7 7 0 1 0 0-14 7 7 0 0 0 0 14zM16 16l4 4',ask:'M4 5h16v14H4zM4 13h5l1 2h4l1-2h5',clock:'M12 20a8 8 0 1 0 0-16 8 8 0 0 0 0 16zM12 8v4l3 2',pin:'M12 21s7-6 7-11a7 7 0 1 0-14 0c0 5 7 11 7 11zM12 12a2 2 0 1 0 0-4 2 2 0 0 0 0 4z',turn:'M5 12a7 7 0 1 0 2-5M5 4v4h4',prev:'M15 5l-7 7 7 7',next:'M9 5l7 7-7 7',sheet:'M6 3h8l4 4v14H6zM14 3v4h4',plus:'M12 5v14M5 12h14',fotos:'M4 5h16v14H4zM4 16l5-5 4 4 3-3 4 4M15.500 9.500h.01',lista:'M9 6h11M9 12h11M9 18h11M4.500 6h.01M4.500 12h.01M4.500 18h.01',send:'M4 12 20 4l-5 16-4-7zM11 13l9-9',pc:'M3 5h18v11H3zM8 20h8M12 16v4M12 7.500v5M9.500 10.500 12 13l2.500-2.500',key:'M14 10a4 4 0 1 0-3.5 4L13 16.500h2v2h2v2h3v-3l-6-5.500z'};
const I=n=>`<svg class="i" viewBox="0 0 24 24" aria-hidden="true"><path d="${P[n]}"/></svg>`;
let PC=[],fp='',B=[],CF=6,D=[],E=[],mini={},cache={},q='',tab=-1,lastB=-1,S=null,timer,hist=[],cur='inicio',busy=false;
const br=x=>x?x.slice(0,10).split('-').reverse().join('/'):'',hour=x=>x.slice(11,16),pl=(n,a='documento',b=a+'s')=>n+' '+(n==1?a:b);
const norm=x=>String(x).normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLowerCase();
const fix=d=>({...d,b:+d.caderno,s:d.aba===''?-1:+d.aba,dig:lerFolha(d.folha),ris:lerFolha(d.riscos)});
// folha digitada guardada: lista de linhas com a posição no papel
function lerFolha(t){try{const l=JSON.parse(t||'[]');return Array.isArray(l)?l.map((x,n)=>({...x,n})):[]}catch(_){return[]}}
const sorted=a=>[...a].sort((x,y)=>y.registrado.localeCompare(x.registrado)),inB=b=>sorted(D.filter(d=>d.b==b));
// ordem dos cadernos: pela data escrita no papel ou pela de inclusão; tocar de novo inverte. Papel sem data usa a da digitalização
let ordem='inclusao',antigos=false;try{[ordem,antigos]=JSON.parse(localStorage.getItem('cadernos-ordem'))||[ordem,antigos]}catch(_){}
const ordena=a=>{const v=antigos?-1:1,r=(x,y)=>v*y.registrado.localeCompare(x.registrado);return[...a].sort((x,y)=>ordem!='doc'?r(x,y):v*dataDe(y).localeCompare(dataDe(x))||r(x,y))};
const dataDe=d=>d.dataDoc||d.registrado.slice(0,10);
const botoesOrdem=()=>`<div class="row pac ord" role="group" aria-label="Ordenar por"><span>Ordenar por</span>${[['doc','Data do documento'],['inclusao','Data de inclusão']].map(([k,t])=>`<button class="btn" data-ord="${k}" aria-pressed="${ordem==k}" aria-label="${t}${ordem==k?(antigos?', mais antigos primeiro':', mais novos primeiro'):''}">${t}${ordem==k?`<i class="seta">${antigos?'↑':'↓'}</i>`:''}</button>`).join('')}</div>`;
const naOrdem=()=>{const l=B.map((b,i)=>[b,i]),k=l.findIndex(x=>norm(x[0].nome)=='topicos');if(k>0)l.unshift(...l.splice(k,1));return l};
const where=d=>B[d.b].nome+(d.s<0?'':' > '+B[d.b].abas[d.s]);
const say=(x,t=3500)=>{$('say').textContent=x;clearTimeout(timer);timer=setTimeout(()=>$('say').textContent='',t)};
const fail=e=>{console.error(e);say('Não deu certo: '+(e&&e.message||'verifique a internet e tente de novo.'),7000)};
const card=(d,full)=>`<a href="#doc-${d.id}" style="--c:${B[d.b].cor}"><div class="thumb"><div class="paper">${mini[d.id]?`<img src="${mini[d.id]}" alt="">`:`<i class="wait" data-m="${d.id}"></i>`}</div></div><b>${esc(d.tipo)}</b><small>${esc(d.emissor)||'&nbsp;'}</small><small${d.pend?' class="pend"':''}>${d.pend?'Guardando':full?esc(where(d)):ordem!='doc'?'Incluído em '+br(d.registrado):br(dataDe(d))+(d.dataDoc?'':', digitalização')}</small></a>`;
async function thumbs(){const ids=[...document.querySelectorAll('[data-m]')].map(x=>x.dataset.m).filter(i=>!(i in mini)).slice(0,24);if(!ids.length)return;ids.forEach(i=>mini[i]='');try{const o=await srv('minis',ids);for(const i of ids){mini[i]=o[i]||'';if(mini[i])BD.poe('m:'+i,[i,mini[i]]);const x=document.querySelector(`[data-m="${i}"]`);if(x&&mini[i]){const g=new Image();g.src=mini[i];g.alt='';x.replaceWith(g)}}}catch(e){ids.forEach(i=>delete mini[i]);return}thumbs()}
const opts=(b,s)=>naOrdem().map(([c,i])=>c.abas.length?`<optgroup label="${c.nome}">${c.abas.map((t,j)=>`<option value="${i},${j}" ${b==i&&s==j?'selected':''}>${c.nome} > ${t}</option>`).join('')}</optgroup>`:`<option value="${i},-1" ${b==i?'selected':''}>${c.nome}</option>`).join('');
const campo=(id,t,v,x='')=>`<label>${t}<input class="txt" id="${id}" value="${esc(v)}" ${x}></label>`;
// quem é o paciente deste documento, entre os nomes da família
const quem=v=>PC.find(p=>norm(v).includes(norm(p)))||'';
const pessoa=(pre,b,v)=>b!=0?campo(pre+'-pessoa','Pessoa',v||''):`<fieldset><legend>Paciente</legend><div class="row">${PC.map(p=>`<button type="button" class="btn" data-pac="${pre}|${p}" aria-pressed="${quem(v)==p}">${p}</button>`).join('')}</div><input type="hidden" id="${pre}-pessoa" value="${esc(quem(v)||v||'')}"></fieldset>`;
// Voltar sobe um nível: documento > aba do caderno > caderno inteiro > início. Avançar refaz o que o Voltar desfez
let deBusca=false,frente=[],andando=false;
const ponto=()=>({h:cur,tab,fp,lastB,deBusca});
function ir(p){andando=true;tab=p.tab;fp=p.fp;lastB=p.lastB;go(p.h);deBusca=!!p.deBusca;andando=false;menu()}
function voltar(){if(cur=='inicio')return;frente.push(ponto());const p={h:'inicio',tab,fp,lastB};
 if(cur.startsWith('doc-')){const d=D.find(x=>'doc-'+x.id==cur);if(deBusca)p.h='busca';else if(d){p.h='caderno-'+d.b;if(d.b!=lastB||(tab>=0&&tab!=d.s)){p.lastB=d.b;p.tab=d.s;p.fp=''}}}
 else if(cur.startsWith('caderno-')&&(tab>=0||fp)){p.h=cur;p.tab=-1;p.fp=''}ir(p)}
function avancar(){const p=frente.pop();if(p)ir(p)}
function menu(){const a=(h,i,t,c='',e='')=>`<a href="#${h}" class="${c}" ${cur==h?'aria-current="page"':''}>${I(i)}${t}${e}</a>`,n=inB(CF).length;
 $('nav').innerHTML='<strong>Cadernos</strong>'+`<div class="vai"><button data-vai="-1" ${cur=='inicio'?'disabled':''}>${I('prev')}Voltar</button><button data-vai="1" ${frente.length?'':'disabled'}>${I('next')}Avançar</button></div>`+a('digitalizar','cam','Digitalizar','go',E.length?`<em>${E.length}</em>`:'')+a('inicio','home','Início')+a('busca','find','Buscar')+a('caderno-'+CF,'ask','Conferir','bk',n?`<em>${n}</em>`:'')+EST().map(([b,i])=>`<a class="bk" href="#caderno-${i}" ${cur=='caderno-'+i?'aria-current="page"':''} style="--c:${b.cor}"><i></i>${b.nome}<em>${inB(i).length}</em></a>`).join('')+'<span class="bk" style="flex:1"></span>'+(pcApp?`<button class="bk pc" id="instala">${I('pc')}Instalar no PC</button>`:'')+a('atalho','key','Botão do iPhone','bk')}
// instalar no PC pelo Chrome ou Edge. No iPhone o manifesto fica de fora: ele faria o ícone abrir sem a chave do aparelho
let pcApp=null;if(API&&!/iPhone|iPad|iPod/.test(navigator.userAgent)&&!(/Mac/.test(navigator.userAgent)&&navigator.maxTouchPoints>1)){const l=document.createElement('link');l.rel='manifest';l.href='app.webmanifest';document.head.append(l);addEventListener('beforeinstallprompt',e=>{e.preventDefault();pcApp=e;if(B.length)menu()});addEventListener('appinstalled',()=>{pcApp=null;if(B.length)menu();say('Instalado. Agora fixe o ícone na barra de tarefas.',9000)})}
const EST=()=>naOrdem().filter(x=>x[1]!=CF),FIG=['saude','dinheiro','id','casa','mala','mochila','','notas'];
// transcrição em texto simples: "- " vira tópico, "[x]" vira item feito, linha terminada em ":" vira subtítulo
const duvida=t=>esc(t).replace(/((?:\b\d[\d.,]*\s+)?\S+)\s*\[\?\]/g,'<mark title="Confira no papel">$1</mark>');
const topicos=t=>{let h='',ul=0;const f=()=>{if(ul){h+='</ul>';ul=0}};for(const l of String(t).split(/\r?\n/)){const x=/^\s*[-•*]\s+(.*)/.exec(l);if(x){if(!ul){h+='<ul>';ul=1}const k=/^\[(x| )\]\s*(.*)/i.exec(x[1]);h+=`<li${k?` class="${k[1]==' '?'aberto':'feito'}"`:/^\s{2,}/.test(l)?' class="sub"':''}>${duvida(k?k[2]:x[1])}</li>`}else if(l.trim()){f();h+=`<p${/:\s*$/.test(l)?' class="st"':''}>${duvida(l.trim())}</p>`}}f();return h};
const V={
inicio(){m.innerHTML=`<div class="bar"><h1>Meus cadernos</h1><a class="find fake" href="#busca">${I('find')}<span>Buscar documentos</span></a></div>${E.length?`<a class="wait-bar" href="#digitalizar"><b>${pl(E.length,'foto')} na Entrada</b><span>Conferir e guardar</span></a>`:''}
<div class="shelf">${EST().map(([b,i])=>`<a class="livro" href="#caderno-${i}" style="--c:${b.cor}"><div class="book"><b>${b.nome}</b><img src="img/${FIG[i]}.png" alt=""></div><small>${pl(inB(i).length)}</small></a>`).join('')}</div>${D.length?`<h2>Registrados por último</h2><div class="docs">${sorted(D).slice(0,10).map(d=>card(d,1)).join('')}</div>`:`<div class="first"><h2>Seu arquivo está vazio</h2><p>Digitalize o primeiro papel para começar.</p><a class="btn main" href="#digitalizar">${I('cam')}Digitalizar</a></div>`}<p class="only"><a href="#caderno-${CF}">Conferir${inB(CF).length?` (${inB(CF).length})`:''}</a><a href="#atalho">Botão do iPhone</a></p>`;thumbs()},
caderno(b){b=+b;if(!B[b])return V.inicio();if(b!=lastB){tab=-1;lastB=b;fp=''}const c=B[b],tot=inB(b),all=b==0&&fp?tot.filter(d=>quem(d.pessoa)==fp):tot,l=ordena(all.filter(d=>tab<0||d.s==tab));
 m.innerHTML=`<div class="top" style="--c:${c.cor}">${FIG[b]?`<img class="fig" src="img/${FIG[b]}.png" alt="">`:''}<div class="crumb"><a href="#inicio">Início</a> / ${c.nome}</div><h1>${c.nome}</h1><div class="tabs">${['Tudo',...c.abas].map((t,i)=>`<button data-tab="${i-1}" aria-pressed="${tab==i-1}">${t} ${i?all.filter(d=>d.s==i-1).length:all.length}</button>`).join('')}</div></div>${b==0?`<div class="row pac" role="group" aria-label="Filtrar por paciente">${['',...PC].map(p=>`<button class="btn" data-fp="${p}" aria-pressed="${fp==p}">${p||'Todos'} ${p?tot.filter(d=>quem(d.pessoa)==p).length:tot.length}</button>`).join('')}</div>`:''}${tot.length?botoesOrdem():''}<div class="docs" style="margin-top:26px">${l.map(d=>card(d)).join('')}</div>${l.length?'':`<p class="none">${b==CF?'Nada para conferir. Tudo está no caderno certo.':fp?'Nenhum documento de '+fp+' aqui.':'Ainda não há documentos aqui.'}</p>`}`;thumbs()},
doc(i){const d=D.find(x=>x.id==i);if(!d)return V.inicio();const l=ordena(inB(d.b)).filter(x=>d.b!=lastB||((tab<0||d.s!=tab||x.s==tab)&&(!fp||quem(d.pessoa)!=fp||quem(x.pessoa)==fp))),k=l.indexOf(d),go=(x,t,ic)=>`<a class="btn" ${x?`href="#doc-${x.id}"`:'aria-disabled="true"'}>${ic=='prev'?I(ic)+t:t+I(ic)}</a>`;
 m.innerHTML=`<div class="crumb"><a href="#inicio">Início</a> / <a href="#caderno-${d.b}">${B[d.b].nome}</a>${d.s<0?'':` / <a href="#caderno-${d.b}" data-to="${d.s}">${B[d.b].abas[d.s]}</a>`}</div>
<div class="one"><div class="stage" id="pgs">${mini[d.id]?`<img class="blur" src="${mini[d.id]}" alt="">`:'<p class="note">Abrindo o documento</p>'}</div><div><h1 style="font-size:28px">${esc(d.tipo)}</h1><dl>${[['Quem emitiu',d.emissor],[d.b==0?'Paciente':'Pessoa',d.pessoa],['Data do documento',d.dataDoc?br(d.dataDoc):br(d.registrado)+' (da digitalização; o papel não tem data)']].filter(x=>x[1]).map(x=>`<div><dt>${x[0]}</dt><dd>${esc(x[1])}</dd></div>`).join('')}</dl>
<div class="row" style="margin-bottom:12px">${go(l[k-1],'Anterior','prev')}${go(l[k+1],'Próximo','next')}</div><div class="row" style="margin-bottom:16px"><button class="btn main" id="envia" data-env="${d.id}" disabled>${I('send')}Enviar por WhatsApp</button>${d.pend?'':`<a class="btn" target="_blank" rel="noopener" href="${esc(d.link)}">Abrir PDF</a>`}</div>${d.pend?`<p class="note" style="margin-bottom:12px" id="pend">${naFila(d.id)}</p>`:''}<div class="note" id="env" aria-live="polite"></div>
${d.pend&&!d.transcricao?'':`<section class="tr"><h2>${I('lista')}Transcrição</h2>${d.transcricao?`<div class="tx">${topicos(d.transcricao)}</div>${/\[\?\]/.test(d.transcricao)?'<p class="note">O amarelo marca palavras em que o Claude ficou em dúvida. Confira no papel.</p>':''}<button class="btn" data-copia="${d.id}">Copiar texto</button>`:d.leitura=='pedida'?'':`<p class="note">${d.leitura=='feita'?'O Claude leu este papel e não achou texto escrito à mão.':'O Claude ainda não leu este papel.'}</p><button class="btn" data-pede="${d.id}">Pedir leitura do Claude</button>`}${d.leitura=='pedida'?d.pend?'':`<p class="note" style="margin-top:10px">${espera()}</p>`:d.transcricao&&!d.dig.length?`<button class="btn" data-pede="${d.id}" style="margin-left:8px">Criar folha digitada</button>`:''}</section>`}
${d.pend?'':`<details><summary>Editar ou mudar de caderno</summary>${campo('e-tipo','Nome',d.tipo)}${campo('e-emissor','Quem emitiu',d.emissor)}<div id="e-pw">${pessoa('e',d.b,d.pessoa)}</div>${campo('e-data','Data do documento',d.dataDoc,'type="date"')}${d.transcricao?`<label>Transcrição<textarea class="txt" id="e-tr" rows="8">${esc(d.transcricao)}</textarea></label>`:''}${d.dig.length?`<label>Folha digitada, uma linha do papel em cada linha<textarea class="txt" id="e-dig" rows="8">${esc(textoDig(d).join('\n'))}</textarea></label>`:''}<label>Guardar em<select id="e-onde">${opts(d.b,d.s)}</select></label><div class="row"><button class="btn main" data-edit="${d.id}">Salvar alterações</button><button class="btn" data-refaz="${d.id}">Refazer a correção da foto</button><button class="btn" data-del="${d.id}">Excluir</button></div></details>`}
<div class="quiet"><div>${I('clock')}Registrado em ${br(d.registrado)} às ${hour(d.registrado)}</div>${d.lugar?`<div>${I('pin')}${esc(d.lugar)}</div>`:''}<div>${I('sheet')}PDF, ${pl(+d.paginas,'página')}</div></div></div></div>`;abrir(d.id)},
busca(){m.innerHTML=`<div class="bar"><h1>Buscar</h1><div class="find">${I('find')}<input id="q" type="search" placeholder="Tipo, pessoa, lugar ou palavra do papel" aria-label="Buscar documentos" value="${esc(q)}"></div></div><p class="note" id="qn" aria-live="polite"></p><div class="docs" id="qr"></div>`;hits();$('q').focus({preventScroll:true})},
digitalizar(){if(S)return tela();
 m.innerHTML=`<div class="bar"><h1>Digitalizar</h1></div>${E.length?`<h2>Na Entrada</h2><div class="fila">${E.map(e=>`<div><span><b>${br(e.registrado)} às ${hour(e.registrado)}</b><small>${esc(e.lugar)||'Sem lugar'}</small></span><button class="btn main" data-ent="${e.id}">Corrigir e guardar</button><button class="btn" data-tira="${e.id}">Descartar</button></div>`).join('')}</div>`:''}<div class="tres"><input type="file" id="f-cam" data-f accept="image/*" capture="environment"><label for="f-cam" class="go">${I('cam')}<b>Tirar foto</b><span>Abre a câmera</span></label><input type="file" id="f-gal" data-f accept="image/*" multiple><label for="f-gal">${I('fotos')}<b>Fototeca</b><span>Uma ou mais fotos</span></label><input type="file" id="f-arq" data-f accept="application/pdf,.pdf" multiple><label for="f-arq">${I('sheet')}<b>Escolher arquivo</b><span>PDF do app Arquivos</span></label></div><p class="note" style="margin-top:16px">A folha não precisa ficar reta, mas deve aparecer inteira na foto.</p>`},
atalho(){m.innerHTML=`<h1>Botão do iPhone</h1><p style="max-width:60ch;margin:10px 0 18px">O atalho “Guardar documento” envia a foto direto para a Entrada, sem passar pela galeria. Ele precisa da senha abaixo. Não mostre a senha a ninguém.</p><div class="row"><button class="btn main" id="ver">Mostrar senha do atalho</button>${API?'':'<button class="btn" id="troca">Trocar senha</button>'}</div><p id="pw" class="pw" aria-live="polite"></p>${API?`<h2 style="margin-top:32px">Este aparelho</h2><p style="max-width:60ch;margin:8px 0 14px">Ele está conectado por uma chave guardada só aqui. Se perder o aparelho, abra a versão com login do Google e toque em “Desconectar todos”.</p><button class="btn" id="sair">Desconectar este aparelho</button>`:`<h2 style="margin-top:32px">App sem a barra do Google</h2><p style="max-width:60ch;margin:8px 0 14px">Faça isto no aparelho que vai usar. A chave dá acesso aos documentos: não envie o endereço a ninguém.</p><div class="row"><button class="btn main" id="conecta">Conectar este aparelho</button><button class="btn" id="todos">Desconectar todos</button></div><div id="cx" class="row" style="margin-top:14px"></div>`}`}};
// aparelho sem chave, ou chave recém-chegada que ainda precisa ir para o ícone da Tela de Início
function conexao(nova){$('nav').innerHTML='<strong>Cadernos</strong>';m.innerHTML=nova?`<div class="first"><h1>Aparelho conectado</h1><p>No iPhone, falta criar o ícone, sem sair desta tela:</p><ol><li>Toque em Compartilhar, no Safari.</li><li>Toque em <b>Adicionar à Tela de Início</b>.</li><li>Abra o app pelo ícone novo.</li></ol><p class="note">O ícone leva a chave junto. Não envie este endereço a ninguém.</p><button class="btn main" id="usar">Usar no navegador</button></div>`:`<div class="first"><h1>Conectar aparelho</h1><p>Toque no botão abaixo, entre com a sua conta do Google e toque em <b>Conectar este aparelho</b>.</p><a class="btn main" target="_blank" rel="noopener" href="${window.LOGIN_CADERNOS}">Abrir com login do Google</a><label style="width:100%">Ou cole a chave copiada<input class="txt" id="ck" autocomplete="off" autocapitalize="off" spellcheck="false" type="password"></label><button class="btn" id="cole">Conectar</button></div>`}
function hits(){const k=norm(q.trim()),l=sorted(D).filter(d=>k&&k.split(/\s+/).every(w=>norm([d.tipo,d.emissor,d.pessoa,d.lugar,br(d.dataDoc),br(d.registrado),where(d),d.texto,d.transcricao].join(' ')).includes(w)));$('qn').textContent=k?pl(l.length)+(l.length==1?' encontrado':' encontrados'):'Procura também nas palavras escritas no papel.';$('qr').innerHTML=l.slice(0,60).map(d=>card(d,1)).join('');thumbs()}
// PDF: primeiro o que já está no aparelho; o resto vem do Google e fica guardado
const rede={},baixa=id=>rede[id]=rede[id]||srv('pdf',id).then(async b=>{if(chave&&!await BD.poe('p:'+id,b))cheio=true;return b}).finally(()=>delete rede[id]);
let cheio=false,adiantando=false;
// adianta, um de cada vez, os documentos mais recentes, para abrirem nítidos na hora
async function adianta(){if(adiantando||cheio||(navigator.connection&&navigator.connection.saveData))return;adiantando=true;try{const ids=sorted(D).filter(d=>!d.pend).slice(0,60).map(d=>d.id),tem=await BD.nomes('p:');for(const k of tem)if(!D.some(d=>'p:'+d.id==k))BD.tira(k);for(const i of ids){if(cheio||document.hidden||!chave)break;if(!tem.includes('p:'+i)&&!cache[i]&&D.some(d=>d.id==i))await baixa(i)}}catch(e){console.warn(e)}adiantando=false}
async function abrir(id){try{if(!cache[id]){const b=await BD.pega('p:'+id)||await baixa(id);cache[id]={p:PDF.pages(b),b}}if(cur!='doc-'+id)return;const d=D.find(x=>x.id==id),A=cache[id].p.map((u,i)=>`<img src="${u}" draggable="false" alt="Página ${i+1}">`),F=digitadas(d).map((f,i)=>Folha.svg(f,'Folha digitada '+(i+1))),t=[...A,...F];
 $('pgs').innerHTML=t.length<2?t.join(''):`${F.length?`<div class="vista" role="group" aria-label="Versão"><button data-vista="0" aria-pressed="true">Manuscrito</button><button data-vista="${A.length}" aria-pressed="false">Digitada</button></div>`:''}<div class="trilho" id="trilho" tabindex="0" aria-label="Arraste para o lado para trocar de página">${t.map(x=>`<div>${x}</div>`).join('')}</div><p class="conta" id="conta"></p>${F.length?`<div class="mexe"><button class="btn" data-mexe="${id}" data-em="org">${I('lista')}Organizar</button><button class="btn" data-mexe="${id}" data-em="ris">${I('caneta')}Rabiscar</button></div>`:''}`;
 $('pgs').classList.toggle('com',t.length>1);if(t.length>1){trilho(A.length,t.length);if(naDig&&F.length){const x=$('trilho');x.scrollLeft=A.length*x.clientWidth}}naDig=false;$('envia').disabled=false}catch(e){fail(e)}}
// linhas digitadas de um documento, uma folha A4 por página do papel
const deitada=(d,i)=>{const f=cache[d.id]&&(cache[d.id].f=cache[d.id].f||PDF.fotos(cache[d.id].b).map(x=>x.w>x.h))||[];return!!f[i]};
const digitadas=d=>{const n=Math.max(0,...d.dig.map(l=>+l.p||1),...d.ris.map(r=>+r.p||1)),o=[];for(let p=1;p<=n;p++){const l=d.dig.filter(l=>(+l.p||1)==p),r=d.ris.filter(r=>r.p==p);if(l.length||r.length)o.push(Folha.risca(Folha.monta(l,deitada(d,p-1)),r))}return o};
// organizar e rabiscar: tela própria; o que não foi salvo fica guardado enquanto o app estiver aberto
const rasc={};let naDig=false;
async function mexer(d,modo){const id=d.id;if(!emDia){say('Conferindo a versão mais nova',9000);await primeira;say('');d=D.find(x=>x.id==id);if(!d||cur!='doc-'+id||$('ed'))return}Editor.abre({modo,folha:d.dig,riscos:d.ris.map(({n,...r})=>r),deitada:i=>deitada(d,i),rascunho:rasc[id],guarda:s=>{s?rasc[id]=s:delete rasc[id]},salva:async m=>{try{const r=fix(await srv('editar',id,m));if('riscos'in m&&m.riscos.length!=r.ris.length)throw new Error('os rabiscos não foram guardados. Atualize o app e tente de novo.');D=D.map(x=>x.id==id?r:x)}catch(z){fail(z);throw z}},fecha:ok=>{if(cur!='doc-'+id)return;naDig=true;route();if(ok)say('Folha digitada salva')}});if(rasc[id])say('Recuperei o que você não tinha salvado')}
// visto direto na folha: toque na caixinha
let salvando=Promise.resolve(),ultimo=0;
function visto(n){if(!emDia){const h=cur;primeira.then(()=>{if(cur==h)visto(n)});return}if(Date.now()-ultimo<350)return;ultimo=Date.now();const id=cur.slice(4),d=D.find(x=>x.id==id),l=d&&d.dig[n];if(!l)return;const a=l.t;l.t=/^\[x\]/i.test(a)?a.replace(/^\[x\]/i,'[ ]'):a.replace(/^\[ \]/,'[x]');const F=digitadas(d),V=document.querySelectorAll('#trilho .dig, #pgs>.dig');F.forEach((f,i)=>{if(V[i])V[i].outerHTML=Folha.svg(f,'Folha digitada '+(i+1))});
 salvando=salvando.then(async()=>{const x=D.find(z=>z.id==id);const r=fix(await srv('editar',id,{folha:x.dig.map(({n,...z})=>z)}));D=D.map(z=>z.id==id?{...r,dig:z.dig}:z)}).catch(z=>{l.t=a;if(cur=='doc-'+id)abrir(id);fail(z)})}
const textoDig=d=>d.dig.filter(l=>l.t!='{').map(l=>l.t);
// texto editado volta para os mesmos lugares; linha a mais entra embaixo da última
function trocaDig(d,txt){const v=txt.split(/\r?\n/),L=d.dig.filter(l=>l.t!='{'),o=[];while(v.length&&!v[v.length-1].trim())v.pop();v.forEach((t,i)=>{if(!t.trim())return;const b=L[i];if(b)o.push({...b,t:t.trim()});else{const u=o[o.length-1]||{p:1,x:80,y:60,w:200};o.push({p:u.p,x:u.x,y:Math.min(980,u.y+32),w:t.length*13,t:t.trim(),...(u.b?{b:Math.max(...d.dig.map(l=>l.b||0),...o.map(l=>l.b||0))+1}:{})})}});return[...o,...d.dig.filter(l=>l.t=='{')].map(({n,...l})=>l)}
// páginas lado a lado: dedo no celular, mouse no PC ou os botões
function trilho(nA,n){const x=$('trilho');let at=-1;const v=()=>{const i=Math.round(x.scrollLeft/x.clientWidth);if(i==at)return;at=i;document.querySelectorAll('[data-vista]').forEach(b=>b.setAttribute('aria-pressed',(+b.dataset.vista>0)==(i>=nA)));$('conta').textContent=`Página ${i+1} de ${n}`+(i<n-1?'. Arraste para o lado':'')};x.addEventListener('scroll',v,{passive:true});v();
 let p=null;x.addEventListener('pointerdown',e=>{if(e.pointerType=='mouse'&&!e.button){p={x:e.clientX,s:x.scrollLeft};x.classList.add('pega');x.setPointerCapture(e.pointerId)}});x.addEventListener('pointermove',e=>{if(p)x.scrollLeft=p.s-(e.clientX-p.x)});
 for(const t of['pointerup','pointercancel'])x.addEventListener(t,e=>{if(!p)return;const dx=e.clientX-p.x;if(t=='pointerup'&&Math.abs(dx)<6){const h=document.elementsFromPoint(e.clientX,e.clientY).find(z=>z.dataset&&z.dataset.cx);if(h){p=null;x.classList.remove('pega');return visto(+h.dataset.cx)}}const i=Math.min(n-1,Math.max(0,Math.round(p.s/x.clientWidth)+(Math.abs(dx)>50?-Math.sign(dx):0)));p=null;x.scrollTo({left:i*x.clientWidth,behavior:'smooth'});setTimeout(()=>x.classList.remove('pega'),380)})}
// nome do arquivo que vai para outra pessoa: tipo, paciente e quem emitiu, sem datas
const nomeEnvio=d=>([d.tipo,d.b==0?quem(d.pessoa)||d.pessoa:d.pessoa,d.emissor].filter(Boolean).join(' - ').replace(/[\/\\:*?"<>|]+/g,' ').replace(/\s+/g,' ').trim()||'Documento')+'.pdf';
let direto=true;
// abre a folha de compartilhar do aparelho com o PDF; se a página não puder, oferece uma tela própria para enviar
function escolher(d){if(!digitadas(d).length)return enviar(d,'mao');$('env').innerHTML='<b>O que enviar?</b><div class="row">'+[['duas','As duas'],['mao','Só o manuscrito'],['dig','Só a digitada']].map(([k,t])=>`<button class="btn" data-qual="${k}" data-doc="${d.id}">${t}</button>`).join('')+'</div>'}
async function enviar(d,qual){const c0=cache[d.id];if(!c0)return;const dg=()=>digitadas(d).map(f=>({w:f.w,h:f.h,c:Folha.pdf(f)})),c={b:qual=='mao'?c0.b:PDF.make(qual=='dig'?dg():[...PDF.fotos(c0.b),...dg()])},nome=nomeEnvio(d),f=new File([PDF.bytes(c.b)],nome,{type:'application/pdf'});
 if(direto&&navigator.canShare&&navigator.canShare({files:[f]}))try{await navigator.share({files:[f]});return}catch(e){if(e.name=='AbortError')return;direto=false}
 const j=JSON.stringify(nome).replace(/</g,'\\u003c'),h='<!DOCTYPE html><html lang="pt-BR"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>'+esc(nome)+'</title><style>body{margin:0;font:17px/1.5 system-ui;background:#17181d;color:#fff;padding:24px;text-align:center}button,a{display:block;width:100%;box-sizing:border-box;font:700 18px system-ui;min-height:54px;line-height:54px;border:0;border-radius:14px;background:#ffd23f;color:#17181d;margin:0 0 12px;text-decoration:none}[hidden]{display:none}a{background:#31333d;color:#fff}img{width:100%;max-width:520px;background:#fff;margin-top:12px}p{overflow-wrap:anywhere}</style><p>'+esc(nome)+'</p><button id="b">Escolher WhatsApp</button><a id="a">Baixar PDF</a><p id="t"></p><img alt="" src="data:image/jpeg;base64,'+PDF.first(c0.b)+'"><script>const n='+j+',s=atob("'+c.b+'"),u=new Uint8Array(s.length);for(let i=0;i<s.length;i++)u[i]=s.charCodeAt(i);const f=new File([u],n,{type:"application/pdf"}),a=document.getElementById("a"),b=document.getElementById("b");a.href=URL.createObjectURL(f);a.download=n;b.hidden=!(navigator.canShare&&navigator.canShare({files:[f]}));b.onclick=()=>navigator.share({files:[f]}).catch(e=>{if(e.name!="AbortError")document.getElementById("t").textContent="Este navegador não deixou enviar direto. Toque em Baixar PDF e anexe no WhatsApp."})<\/script></html>';
 if(API){if($('env')){$('env').innerHTML='<a class="btn main">Baixar PDF</a>';const x=$('env').firstChild;x.href=URL.createObjectURL(f);x.download=nome}return}
 if($('env'))$('env').innerHTML='<a class="btn main" target="_blank" href="'+URL.createObjectURL(new Blob([h],{type:'text/html'}))+'">Continuar o envio</a>'}

/* ---- digitalização ---- */
const nova=(img,ent)=>{const src=Scan.shrink(img,2600),r=Scan.detect(src);return{src,quad:r.q,sure:r.ok,mode:'cor',spin:0,pag:'a4',ent}};
// arquivo PDF: cada página vira imagem, já reta, sem procurar folha
async function doPdf(f){const L=await import('./pdfjs/pdf.min.mjs');L.GlobalWorkerOptions.workerSrc='pdfjs/pdf.worker.min.mjs';const t=L.getDocument({data:await f.arrayBuffer(),isEvalSupported:false}),d=await t.promise,o=[];if(d.numPages>30)throw new Error('esse PDF tem mais de 30 páginas.');for(let i=1;i<=d.numPages;i++){const g=await d.getPage(i),v0=g.getViewport({scale:1}),v=g.getViewport({scale:2200/Math.max(v0.width,v0.height)}),c=document.createElement('canvas');c.width=Math.round(v.width);c.height=Math.round(v.height);await g.render({canvasContext:c.getContext('2d'),viewport:v}).promise;let x='';try{x=(await g.getTextContent()).items.map(z=>z.str+(z.hasEOL?'\n':' ')).join('')}catch(_){}o.push({src:c,quad:[[0,0],[1,0],[1,1],[0,1]],sure:true,mode:'original',spin:0,pag:'orig',pdf:1,textoPdf:x})}t.destroy();return o}
const novoS=()=>({pages:[],n:0,ents:[],ler:true,reg:'',lugar:'',texto:'',f:{},read:0,b:CF,s:-1});
async function carregar(u){const i=new Image();i.src=u;await i.decode();return i}
async function arquivos(fs){S=S||novoS();const first=!S.pages.length;let bad=0;for(const f of fs){if(/pdf$/i.test(f.type||f.name)){say('Abrindo o PDF',20000);try{S.pages.push(...await doPdf(f));say('')}catch(e){console.error(e);bad++}continue}const u=URL.createObjectURL(f);try{S.pages.push(nova(await carregar(u)))}catch(_){bad++}URL.revokeObjectURL(u)}if(bad)say('Um arquivo não pôde ser aberto. Use uma foto ou um PDF sem senha.');if(!S.pages.length){S=null;return V.digitalizar()}S.n=first?0:S.pages.length-1;tela();lerTudo()}
async function daEntrada(id){const e=E.find(x=>x.id==id);if(!e)return;say('Abrindo a foto',20000);try{const i=await carregar('data:image/jpeg;base64,'+await srv('fotoEntrada',id));S=S||novoS();if(!S.reg){S.reg=e.registrado;S.lugar=e.lugar}S.ents.push(id);S.pages.push(nova(i,id));S.n=S.pages.length-1;say('');if(cur!='digitalizar')go('digitalizar');else tela();lerTudo()}catch(x){fail(x)}}
const pronta=p=>{const k=[p.quad.join(),p.mode,p.spin%4,p.pag,p.esc].join('|');if(p.out&&p.k==k)return p.out;p.k=k;return p.out=p.pdf?Scan.turn(p.src,p.spin):Scan.process(p.src,p.quad,p)};
// abre de novo a foto original de um documento guardado, para refazer a correção
async function refazer(d){say('Abrindo a foto original',20000);const l=await srv('fotosDe',d.id),s=novoS();s.troca=d.id;s.reg=d.registrado;s.lugar=d.lugar;s.transcricao=d.transcricao;s.leitura=d.leitura;s.ler=d.leitura=='pedida'||!!d.transcricao;for(const x of l)s.pages.push(nova(await carregar('data:image/jpeg;base64,'+x)));if(d.b!=CF){Object.assign(s,{b:d.b,s:d.s,tipo:d.tipo,emissor:d.emissor,pessoa:d.pessoa,data:d.dataDoc});s.f={onde:1,tipo:1,emissor:!!d.emissor,pessoa:!!d.pessoa,data:!!d.dataDoc}}S=s;say('');go('digitalizar');lerTudo()}
const jpg=(c,q)=>c.toDataURL('image/jpeg',q);
// a leitura do texto corre por fora: dá para guardar sem esperar por ela
function lerTudo(){const s=S;s.lendo=Promise.all([s.lendo,ler1(s)])}
async function ler1(s){for(const p of[...s.pages]){if(p.lida)continue;p.lida=1;s.read++;if(S==s)estado();await new Promise(r=>setTimeout(r,120));if(s.fim)return;try{const m=Scan.manuscrito(p.out||pronta(p));const r=await srv('lerTexto',jpg(Scan.shrink(p.out||pronta(p),1700),.82).split(',')[1],p.ent||'');p.texto=p.textoPdf&&p.textoPdf.length>r.texto.length?p.textoPdf.slice(0,20000):r.texto;if(m&&!r.certo&&B[CF+1]){r.caderno=CF+1;r.aba=B[CF+1].abas.length-1;r.tipo='Anotação';r.topicos=1}if(!s.sug||(!s.sug.certo&&r.certo)){s.sug=r;if(S==s)sugerir(r)}}catch(e){console.error(e)}s.read--;if(S==s)estado()}}
function sugerir(r){const set=(k,v)=>{if(!S.f[k]&&$('s-'+k)){$('s-'+k).value=v;S[k]=v}};set('tipo',r.tipo);set('emissor',r.emissor);set('pessoa',r.pessoa);set('data',r.dataDoc);if(!S.f.onde&&$('s-onde')){S.b=r.caderno;S.s=r.aba;$('s-onde').value=r.caderno+','+r.aba;$('s-pw').innerHTML=pessoa('s',S.b,S.pessoa)}}
function estado(){const x=$('st');if(!x||!S)return;x.textContent=S.read?'Lendo o texto para sugerir o caderno. Já pode guardar.':S.sug?(S.sug.certo?'Caderno sugerido pelo texto. O Claude confere depois de guardar.':S.sug.topicos?'Anotação à mão. O Claude acha o tema depois de guardar.':'Pode guardar assim. O Claude acha o tema depois.'):'Pode guardar assim. O Claude lê o papel depois.';$('save').disabled=busy}
function tela(){const p=S.pages[S.n];
 m.innerHTML=`<div class="bar"><div><h1>Digitalizar</h1><p class="note">${p.pdf?'PDF aberto. As páginas ficam como no arquivo.':p.sure?'Folha encontrada. Para ajustar, toque na foto.':'Não achei as bordas. Toque na foto e marque os cantos.'}</p></div><button class="btn" id="again">Cancelar</button></div>
<div class="row pgs">${S.pages.map((_,i)=>`<button class="btn" data-pg="${i}" aria-pressed="${i==S.n}">Página ${i+1}</button>`).join('')}<input type="file" id="f" data-f accept="image/*" multiple><label for="f" class="btn">${I('plus')}Página</label>${E.some(e=>!S.ents.includes(e.id))?'<button class="btn" id="mais">Juntar próxima da Entrada</button>':''}${S.pages.length>1?'<button class="btn" id="sai">Remover esta</button>':''}</div>
<div class="scan"><figure><figcaption>Foto original</figcaption>${p.pdf?'':'<button class="foto" data-bordas aria-label="Ajustar bordas">'}<div class="pic" id="pic"><svg viewBox="0 0 1 1" preserveAspectRatio="none"><polygon id="pg"/></svg></div>${p.pdf?'':`</button><button class="btn${p.sure?'':' main'}" data-bordas>Ajustar bordas</button>`}</figure><figure><figcaption id="cap">Documento pronto</figcaption><canvas id="out"></canvas></figure>
<div class="side">${p.pdf?'':`<fieldset><legend>Página</legend><div class="row">${[['a4','Folha A4'],['orig','Tamanho original']].map(([k,t])=>`<button type="button" class="btn" data-pag="${k}" aria-pressed="${p.pag==k}">${t}</button>`).join('')}<span class="row" id="esc"><button type="button" class="btn" data-esc="-1">Menor</button><button type="button" class="btn" data-esc="1">Maior</button></span></div></fieldset><fieldset><legend>Acabamento</legend><div class="row">${[['cor','Cor limpa'],['pb','Preto e branco'],['original','Sem tratamento']].map(([k,t])=>`<button type="button" class="btn" data-mode="${k}" aria-pressed="${p.mode==k}">${t}</button>`).join('')}</div></fieldset>`}<div class="row" style="margin-bottom:16px"><button class="btn" id="rot">${I('turn')}Girar</button></div><p class="note" id="st" aria-live="polite" style="margin-bottom:12px"></p>
<label>Guardar em<select id="s-onde">${opts(S.b,S.s)}</select></label>${campo('s-tipo','Nome',S.tipo||'')}${campo('s-emissor','Quem emitiu',S.emissor||'')}<div id="s-pw">${pessoa('s',S.b,S.pessoa)}</div>${campo('s-data','Data do documento',S.data||'','type="date"')}${campo('s-lugar','Lugar',S.lugar||'')}<label class="liga"><input type="checkbox" id="s-ler" ${S.ler?'checked':''}><span><b>Leitura pelo Claude</b>Acha o tema, preenche os dados e transcreve o que está à mão.</span></label><button class="btn main" id="save" style="width:100%">Guardar no caderno</button></div></div>`;
 $('pic').prepend(p.src);place();estado();depois()}
// a tela aparece primeiro; a correção da folha vem em seguida
function depois(){const s=S,p=S.pages[S.n];if($('cap'))$('cap').textContent='Endireitando';setTimeout(()=>{if(S!=s||S.pages[S.n]!=p||!$('out'))return;render();$('cap').textContent='Documento pronto'},40)}
function bordas(){const p=S.pages[S.n];Bordas.abre({src:p.src,quad:p.quad,detecta:()=>Scan.detect(p.src),pronto:q=>{const m=Math.max(...q.map((c,i)=>Math.hypot(c[0]-p.quad[i][0],c[1]-p.quad[i][1])));if(!m&&p.sure)return;p.quad=q;p.sure=true;if(m>.03)p.lida=0;if(S&&S.pages[S.n]==p){tela();lerTudo()}}})}
function place(){const p=S.pages[S.n];$('pg').setAttribute('points',p.quad.map(x=>x.join()).join(' '))}
function render(){const p=S.pages[S.n],f=pronta(p),o=$('out');if(!o)return;if($('esc'))$('esc').hidden=p.pag!='a4'||!f.esc;o.width=f.width;o.height=f.height;o.getContext('2d').drawImage(f,0,0)}
const agora=()=>{const t=new Date(),z=n=>String(n).padStart(2,'0');return`${t.getFullYear()}-${z(t.getMonth()+1)}-${z(t.getDate())}T${z(t.getHours())}:${z(t.getMinutes())}`};
async function salvar(){if(busy)return;busy=true;$('save').disabled=true;$('save').textContent='Guardando';const s=S;await new Promise(r=>setTimeout(r,30));try{
 const outs=s.pages.map(p=>p.out||pronta(p)),[b,a]=$('s-onde').value.split(',');const ler=$('s-ler').checked;let c=Scan.shrink(outs[0],340),k=.7,th=jpg(c,k);while(th.length>48000&&k>.2)th=jpg(c,k-=.12);if(th.length>48000)th=jpg(Scan.shrink(outs[0],200),.4);
 const id=crypto.randomUUID(),d={id,pdf:PDF.make(outs.map(o=>({w:o.width,h:o.height,j:jpg(o,.86).split(',')[1]}))),mini:th,paginas:outs.length,caderno:b,aba:a,tipo:$('s-tipo').value,emissor:$('s-emissor').value,pessoa:$('s-pessoa').value,dataDoc:$('s-data').value,lugar:$('s-lugar').value,texto:s.pages.map(p=>p.texto||'').join('\n'),registrado:s.reg||agora(),troca:s.troca||'',transcricao:s.transcricao||'',leitura:ler?'pedida':s.leitura=='feita'?'feita':'',fixos:[['tipo','tipo'],['emissor','emissor'],['pessoa','pessoa'],['data','dataDoc'],['onde','onde']].filter(x=>s.f[x[0]]).map(x=>x[1]),entradas:s.ents,originais:s.pages.filter(p=>!p.ent&&!p.pdf).map(p=>jpg(Scan.shrink(p.src,2000),.8).split(',')[1])};
 const doc={pend:1,id,registrado:d.registrado,caderno:b,aba:a,tipo:d.tipo||'Documento',emissor:d.emissor,pessoa:d.pessoa,dataDoc:d.dataDoc,lugar:d.lugar,texto:d.texto.slice(0,1500),paginas:outs.length,transcricao:d.transcricao,leitura:d.leitura,folha:'',riscos:'',link:''},j={id,d,doc},seguro=await BD.poe('f:'+id,j);
 fila.push(j);mini[id]=th;BD.poe('m:'+id,[id,th]);BD.poe('p:'+id,d.pdf);cache[id]={p:PDF.pages(d.pdf),b:d.pdf};D=D.filter(x=>x.id!=d.troca);D.push(fix(doc));E=E.filter(e=>!s.ents.includes(e.id));if(S==s)S=null;busy=false;lastB=+b;tab=+a;if(b==CF)tab=-1;go('doc-'+id,true);say(seguro?'Guardado no aparelho. Enviando ao Drive.':'Enviando ao Drive. Não feche o app até terminar.',5000);manda(j,s)}catch(e){busy=false;if($('save')){$('save').disabled=false;$('save').textContent='Guardar no caderno'}fail(e)}}

/* ---- fila de envio: o papel já aparece no caderno e sobe para o Drive por trás; se cair a internet, tenta de novo ---- */
let fila=[];
const naFila=id=>{const j=fila.find(x=>x.id==id);return j&&j.erro?'Ainda não foi para o Drive: '+esc(j.erro)+' O app tenta de novo sozinho.<br><button class="btn" data-manda="'+id+'" style="margin:10px 8px 0 0">Tentar agora</button><button class="btn" data-desiste="'+id+'">Descartar</button>':'Enviando ao Drive. Pode continuar usando o app.'};
// o que a leitura do texto descobriu depois do toque em Guardar; o que o Renan escolheu não muda
function completa(j,s){const d=j.d;d.texto=s.pages.map(p=>p.texto||'').join('\n');const r=s.sug;if(!r)return;for(const[k,c]of[['tipo','tipo'],['emissor','emissor'],['pessoa','pessoa'],['data','dataDoc']])if(!s.f[k])d[c]=r[c]||'';if(!s.f.onde){d.caderno=r.caderno;d.aba=r.aba}}
async function manda(j,s){if(j.indo)return;j.indo=1;clearTimeout(j.t);try{
 if(s&&s.read){await Promise.race([s.lendo,new Promise(r=>setTimeout(r,30000))]);completa(j,s);BD.poe('f:'+j.id,{id:j.id,d:j.d,doc:j.doc})}
 const r=fix(await srv('guardar',j.d));if(!fila.includes(j))return;fila=fila.filter(x=>x!=j);await BD.tira('f:'+j.id);D=D.some(x=>x.id==j.id)?D.map(x=>x.id==j.id?r:x):[...D,r];if(cur=='doc-'+j.id&&r.b==lastB)tab=r.b==CF?-1:r.s;redesenha([j.id]);say('Guardado em '+where(r));vigia()
 }catch(e){console.warn(e);j.n=(j.n||0)+1;j.erro=e.message=='Failed to fetch'||e.name=='TypeError'?'sem internet.':e.message;if($('pend')&&cur=='doc-'+j.id)$('pend').innerHTML=naFila(j.id);j.t=setTimeout(()=>manda(j),Math.min(120,8*j.n)*1000)}finally{j.indo=0}}
const retoma=()=>{if(!document.hidden)fila.forEach(j=>manda(j))};addEventListener('online',retoma);document.addEventListener('visibilitychange',()=>{retoma();if(!document.hidden&&emDia&&chave){if(Date.now()-visto_>18e4)denovo();setTimeout(adianta,1500)}});

/* ---- lista de documentos: mostra a do aparelho e confere com a do Google ---- */
let emDia=false,primeira=Promise.resolve(),tocou=false,escolhendo=false;
addEventListener('pointerdown',()=>tocou=true,true);
document.addEventListener('click',e=>{if(e.target.matches&&e.target.matches('[data-f]'))escolhendo=true},true);for(const t of['change','cancel'])document.addEventListener(t,e=>{if(e.target.matches&&e.target.matches('[data-f]'))escolhendo=false},true);
async function lista(){for(let i=0;i<5;i++){const v=mut,r=await srv('dados');if(v==mut&&!gravando)return r}return null}
// junta a lista do Google com o que ainda está na fila; devolve os documentos que mudaram
function recebe(r){const antes=new Map(D.map(d=>[d.id,JSON.stringify(d)])),fora=fila.map(j=>j.d.troca),ents=fila.flatMap(j=>j.d.entradas);B=r.cadernos;CF=r.conferir;PC=r.pacientes;CL=r.claude||{};const N=r.docs.map(fix).filter(d=>!fora.includes(d.id)&&!fila.some(j=>j.id==d.id));D=[...N,...fila.map(j=>fix(j.doc))];E=r.entrada.filter(e=>!ents.includes(e.id));const m=D.filter(d=>antes.get(d.id)!=JSON.stringify(d)).map(d=>d.id),ids=new Set(D.map(d=>d.id));for(const i of antes.keys())if(!ids.has(i))m.push(i);return m}
let visto_=0;const denovo=()=>{if(!chave||document.hidden||S||busy)return;visto_=Date.now();lista().then(r=>{if(!r)return;redesenha(recebe(r));anota();vigia();renova()}).catch(()=>setTimeout(denovo,60000))};
// versão nova do app: troca sozinho quando ninguém está mexendo; se estiver, troca na próxima abertura
async function renova(){if(!API)return;try{const s=document.querySelector('script[src*="app.js?v="]').src.split('v=')[1],v=(/app\.js\?v=(\w+)/.exec(await(await fetch('index.html?x='+Date.now(),{cache:'no-store'})).text())||[])[1];if(!v||v==s||sessionStorage.getItem('cadernos-nova')==v||S||busy||fila.length||$('ed')||cur!='inicio'||document.hidden)return;sessionStorage.setItem('cadernos-nova',v);location.replace(location.pathname+'?v='+v)}catch(_){}}
// atualiza a tela sem atrapalhar quem está escrevendo, escolhendo foto ou lendo outro papel
function redesenha(m){if(!m.length)return menu();if(S||busy||$('ed')||(cur=='digitalizar'&&escolhendo)||document.querySelector('details[open]')||/INPUT|TEXTAREA|SELECT/.test(document.activeElement.tagName)||(cur.startsWith('doc-')&&!m.includes(cur.slice(4)))||cur=='atalho')return menu();const y=scrollY,t=$('trilho'),v=t&&t.scrollLeft>5;if(v)naDig=true;route();scrollTo(0,y)}

/* ---- espera pela leitura do Claude: consulta a cada 25 s, por até 12 min, só com a tela aberta ---- */
let CL={},vez=0,relogio;
const espera=()=>!CL.ligado?'Na fila. Falta ligar a leitura do Claude.':CL.erro?'Na fila. O Claude não respondeu agora; o app tenta de novo sozinho.':'O Claude está lendo este papel. O texto aparece aqui em alguns minutos.';
function vigia(){vez=0;clearTimeout(relogio);if(D.some(d=>d.leitura=='pedida'))relogio=setTimeout(olha,25000)}
async function olha(){if(++vez>29)return;if(document.visibilityState=='visible')try{const r=await lista();if(r&&!busy&&!$('ed')){const a=D.filter(d=>d.leitura=='pedida').map(d=>d.id),m=recebe(r),ok=D.filter(d=>a.includes(d.id)&&d.leitura!='pedida');anota();if(m.length)redesenha(m);if(ok.length)say(ok.length==1?'O Claude leu: '+ok[0].tipo:'O Claude leu '+ok.length+' papéis')}}catch(e){console.error(e)}
 if(D.some(d=>d.leitura=='pedida'))relogio=setTimeout(olha,25000)}

/* ---- navegação ---- */
function go(h,troca){if(!andando)frente=[];if(h==cur&&!troca){route();return}if(cur=='busca')deBusca=h.startsWith('doc-');else if(!h.startsWith('doc-'))deBusca=false;if(!troca)hist.push(cur);cur=h;if(API)history[troca?'replaceState':'pushState']({h},'','#'+h);else try{google.script.history[troca?'replace':'push']({h},{},h)}catch(_){}route();scrollTo(0,0);if(h!='busca')m.focus({preventScroll:true})}
function route(){if($('ed')){$('ed').remove();document.documentElement.classList.remove('preso')}menu();const k=cur.indexOf('-'),r=k<0?cur:cur.slice(0,k);(V[r]||V.inicio)(k<0?undefined:cur.slice(k+1))}
document.addEventListener('click',async e=>{const x=e.target.closest('button,a');if(!x){const h=e.target.closest('[data-cx]');if(h&&!e.target.closest('#ed'))visto(+h.dataset.cx);return}const k=x.dataset;
 if(x.tagName=='A'){const h=x.getAttribute('href')||'';if(h[0]=='#'&&h.length>1){e.preventDefault();if(k.to){lastB=+h.split('-')[1];tab=+k.to}go(h.slice(1))}return}
 if(k.vai){k.vai<0?voltar():avancar();document.querySelector(`[data-vai="${k.vai}"]:not(:disabled)`)?.focus({preventScroll:true});return}
 if(k.pac){const[a,p]=k.pac.split('|'),h=$(a+'-pessoa');h.value=h.value==p?'':p;if(a=='s'&&S){S.pessoa=h.value;S.f.pessoa=1}x.closest('.row').querySelectorAll('button').forEach(z=>z.setAttribute('aria-pressed',z.dataset.pac==a+'|'+h.value))}
 else if('fp'in k){fp=k.fp;frente=[];V.caderno(0);menu();document.querySelector(`[data-fp="${fp}"]`).focus()}
 else if(k.ord){if(ordem==k.ord)antigos=!antigos;else{ordem=k.ord;antigos=false}try{localStorage.setItem('cadernos-ordem',JSON.stringify([ordem,antigos]))}catch(_){}V.caderno(lastB);document.querySelector(`[data-ord="${ordem}"]`).focus()}
 else if(k.tab){tab=+k.tab;frente=[];V.caderno(lastB);menu();document.querySelector(`[data-tab="${tab}"]`).focus()}
 else if(k.mode){S.pages[S.n].mode=k.mode;document.querySelectorAll('[data-mode]').forEach(b=>b.setAttribute('aria-pressed',b==x));render()}
 else if(k.pag){S.pages[S.n].pag=k.pag;document.querySelectorAll('[data-pag]').forEach(b=>b.setAttribute('aria-pressed',b==x));render()}
 else if(k.esc){const p=S.pages[S.n];p.esc=Math.min(1,Math.max(.25,Math.round(((p.out.esc||1)+.12*k.esc)*100)/100));render()}
 else if(k.copia){try{await navigator.clipboard.writeText(D.find(d=>d.id==k.copia).transcricao);say('Texto copiado')}catch(z){fail(z)}}
 else if(k.pede){x.disabled=true;try{const r=fix(await srv('pedirTranscricao',k.pede));D=D.map(d=>d.id==r.id?r:d);route();say('Leitura pedida');vigia()}catch(z){x.disabled=false;fail(z)}}
 else if(k.refaz){const z=D.find(d=>d.id==k.refaz);if((z.ris.length||z.dig.some(l=>/^\[/.test(l.t)))&&!k.sure){k.sure=1;x.textContent='Perde caixinhas e rabiscos. Refazer?';x.classList.add('risk');setTimeout(()=>{delete k.sure;x.textContent='Refazer a correção da foto';x.classList.remove('risk')},5000);return}x.disabled=true;try{await refazer(D.find(d=>d.id==k.refaz))}catch(z){x.disabled=false;fail(z)}}
 else if(k.env)escolher(D.find(d=>d.id==k.env));
 else if(k.mexe)mexer(D.find(d=>d.id==k.mexe),k.em);
 else if(k.qual)enviar(D.find(d=>d.id==k.doc),k.qual);
 else if(k.vista){const t=$('trilho');t.scrollTo({left:k.vista*t.clientWidth,behavior:'smooth'})}
 else if(k.pg){S.n=+k.pg;tela()}
 else if('bordas'in k)bordas();
 else if(k.manda){const j=fila.find(j=>j.id==k.manda);if(j){j.erro='';$('pend').innerHTML=naFila(j.id);manda(j)}}
 else if(k.desiste){if(!k.sure){k.sure=1;x.textContent='Confirmar';x.classList.add('risk');return}const j=fila.find(j=>j.id==k.desiste);if(!j||j.indo){say('Está sendo enviado agora. Tente de novo em instantes.');return}clearTimeout(j.t);fila=fila.filter(x=>x!=j);BD.tira('f:'+j.id);D=D.filter(d=>d.id!=j.id);go('caderno-'+j.doc.caderno,true);say('Papel descartado');lista().then(r=>r&&redesenha(recebe(r))).catch(()=>{})}
 else if(k.ent)daEntrada(k.ent);
 else if(x.id=='mais')daEntrada(E.find(e=>!S.ents.includes(e.id)).id);
 else if(x.id=='sai'){const p=S.pages.splice(S.n,1)[0];if(p.ent)S.ents=S.ents.filter(i=>i!=p.ent);S.n=Math.max(0,S.n-1);tela()}
 else if(x.id=='again'){S.fim=1;S=null;V.digitalizar()}
 else if(x.id=='rot'){S.pages[S.n].spin++;render()}
 else if(x.id=='save')salvar();
 else if(k.tira||k.del){if(!k.sure){k.sure=1;x.textContent='Confirmar';x.classList.add('risk');setTimeout(()=>{delete k.sure;x.textContent=k.tira?'Descartar':'Excluir';x.classList.remove('risk')},4000);return}
  x.disabled=true;try{if(k.tira){await srv('descartarEntrada',k.tira);E=E.filter(e=>e.id!=k.tira);say('Foto enviada para a lixeira do Drive');route()}else{const d=D.find(d=>d.id==k.del);await srv('excluir',k.del);D=D.filter(z=>z.id!=d.id);BD.tira('p:'+d.id);BD.tira('m:'+d.id);say('Documento enviado para a lixeira do Drive');go('caderno-'+d.b,true)}}catch(z){x.disabled=false;fail(z)}}
 else if(k.edit){x.disabled=true;const[b,a]=$('e-onde').value.split(',');try{const r=fix(await srv('editar',k.edit,{tipo:$('e-tipo').value,emissor:$('e-emissor').value,pessoa:$('e-pessoa').value,dataDoc:$('e-data').value,caderno:b,aba:a,...($('e-tr')?{transcricao:$('e-tr').value}:{}),...($('e-dig')&&$('e-dig').value!=textoDig(D.find(d=>d.id==k.edit)).join('\n')?{folha:trocaDig(D.find(d=>d.id==k.edit),$('e-dig').value)}:{})}));D=D.map(d=>d.id==r.id?r:d);lastB=r.b;tab=-1;route();say('Alterações salvas em '+where(r))}catch(z){x.disabled=false;fail(z)}}
 else if(x.id=='ver'||x.id=='troca'){x.disabled=true;try{$('pw').textContent=(await srv(x.id=='ver'?'atalho':'trocarSenha')).senha;if(x.id=='troca')say('Senha trocada. Atualize o atalho no iPhone.')}catch(z){fail(z)}x.disabled=false}
 else if(x.id=='conecta'){x.disabled=true;try{const k=(await srv('conectar')).chave;$('cx').innerHTML=`<a class="btn main" target="_blank" rel="noopener noreferrer" href="${PAGINA}#chave=${k}">Abrir o app conectado</a><button class="btn" id="copia">Copiar chave</button>`;$('copia').onclick=async()=>{try{await navigator.clipboard.writeText(k);say('Chave copiada')}catch(z){fail(z)}}}catch(z){fail(z)}x.disabled=false}
 else if(x.id=='todos'||x.id=='sair'){if(!k.sure){k.sure=1;const t=x.textContent;x.textContent='Confirmar';x.classList.add('risk');setTimeout(()=>{delete k.sure;x.textContent=t;x.classList.remove('risk')},4000);return}if(x.id=='sair'){if(fila.length){say('Ainda há papel sendo enviado ao Drive. Espere terminar.',6000);return}guarda('');BD.limpa(1);conexao()}else try{await srv('desconectarTodos');say('Todos os aparelhos foram desconectados')}catch(z){fail(z)}}
 else if(x.id=='instala'&&pcApp){const p=pcApp;p.prompt();const r=await p.userChoice;if(r.outcome=='accepted'){pcApp=null;menu()}}
 else if(x.id=='usar'){history.replaceState(null,'',location.pathname);inicio()}
 else if(x.id=='cole'){const v=$('ck').value.trim().replace(/^.*#chave=/,'');if(!/^[0-9a-f]{64}$/.test(v)){say('Essa chave não está completa.');return}guarda(v);inicio()}
 else if(x.id=='retry')inicio()});
document.addEventListener('change',e=>{const x=e.target;if('f'in x.dataset&&x.files.length)arquivos([...x.files]);if(x.id=='s-ler'){S.f.ler=1;S.ler=x.checked}if(x.id=='s-onde'){S.f.onde=1;[S.b,S.s]=x.value.split(',').map(Number)}if(x.id=='s-onde'||x.id=='e-onde'){const a=x.id[0];$(a+'-pw').innerHTML=pessoa(a,+x.value.split(',')[0],$(a+'-pessoa').value)}});
document.addEventListener('input',e=>{const x=e.target;if(x.id=='q'){q=x.value;hits()}else if(S&&/^s-(?!onde)/.test(x.id)){const k=x.id.slice(2);S.f[k]=1;S[k]=x.value}});
document.addEventListener('keydown',e=>{const k={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[e.key];if(!k)return;if(k[0]&&!$('ed')&&cur.startsWith('doc-')&&e.target.id!='trilho'&&!/SELECT|INPUT|TEXTAREA/.test(e.target.tagName)){const a=document.querySelectorAll('.one .row a')[k[0]>0?1:0],h=a&&a.getAttribute('href');if(h)go(h.slice(1))}});
if(API)addEventListener('popstate',()=>{if(!chave||daURL())return;frente=[];cur=location.hash.slice(1)||'inicio';route()});else try{google.script.history.setChangeHandler(e=>{cur=(e.state&&e.state.h)||'inicio';route()})}catch(_){}
async function inicio(){emDia=false;const c=await BD.pega('dados');fila=(await BD.faixa('f:')).filter(j=>!fila.some(x=>x.id==j.id)).concat(fila);for(const[i,v]of await BD.faixa('m:'))mini[i]=v;
 if(c&&c.docs&&chave){recebe({...c,entrada:[]});route()}else m.innerHTML='<p class="none">Abrindo seus cadernos</p>';
 let pronto;primeira=new Promise(r=>pronto=r);try{const r=await lista();if(!r)throw new Error('tente de novo.');const mud=recebe(r);emDia=true;visto_=Date.now();anota();vigia();if(E.length&&cur=='inicio'&&!hist.length&&!(c&&tocou)){cur='digitalizar';route();if(E.length==1)daEntrada(E[0].id)}else if(!c)route();else redesenha(E.length?[...mud,'entrada']:mud);retoma();setTimeout(adianta,1200);renova()}
 catch(e){if(API&&!chave)return;if(B.length){say('Sem conexão com o Google. Mostrando o que já está neste aparelho.',7000);setTimeout(denovo,30000)}else m.innerHTML=`<h1>Não consegui abrir os cadernos</h1><p style="margin:12px 0">${esc(e.message)}</p><button class="btn main" id="retry">Tentar de novo</button>`}finally{emDia=true;pronto()}}
if(API){const k=daURL(),app=navigator.standalone||matchMedia('(display-mode: standalone)').matches;if(k){guarda(k);if(app){history.replaceState(null,'',location.pathname);inicio()}else conexao(true)}else chave?inicio():conexao()}else inicio();
}
