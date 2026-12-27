// 草稿是输入副本。选项、角色栏、日历和展示顺序取自编剧接口。
function editor(){
 draft=structuredClone(data)
 $('edit').showModal()
 return editDraft('form')
}
function preset(module=draft.pub.m){return editDraft('preset',{module})}
function changeRule(index,key){return editDraft('rule',{index,key})}
function changeRole(index,value){return editDraft('role',{index,value})}
function person(index,name){return editDraft('person',{index,name})}
function addPerson(){return person(-1,$('newPerson').value)}
function distribute(){return editDraft('distribute')}
function addEvent(){return editDraft('addEvent',{key:$('newEvent').value})}
function removeEvent(day){return editDraft('removeEvent',{day})}
function eventDay(day,value){return editDraft('eventDay',{day,value})}
function eventName(day,key){return editDraft('eventName',{day,key})}

async function editDraft(action,args={}){
 const input=draft
 $('launch').disabled=true
 $('form').inert=true
 const result=await ask({op:'draft',action,data:input,form:true,...args})
 if(draft!==input||!$('edit').open)return
 $('form').inert=false
 if(result.error){
  $('err').textContent=result.error
  if(action!=='form'){
   await editDraft('form')
   $('err').textContent=result.error
  }
  return
 }
 draft=result.data
 form(result.form)
 $('launch').disabled=false
}

function extra(text){
 try{
  const value=JSON.parse(text)
  if(!value||Array.isArray(value)||typeof value!=='object')throw Error()
  draft.sec.extras=value
 }catch{
  $('err').textContent='附参需填写 JSON 对象'
  $('launch').disabled=true
  return
 }
 return editDraft('form')
}

function form(sheet){
 const {pub:p,sec:s}=draft
 const select=(field,handler)=>field.note?'<small>'+esc(field.note)+'</small>':
  '<select onchange="'+handler+'">'+opts(field.items,field.value)+'</select>'
 const number=(k,t)=>'<label>'+t+'<input type="number" min="1" value="'+esc(p[k])+'" oninput="draft.pub.'+k+'=+this.value"></label>'
 $('err').textContent=sheet.warning
 $('form').innerHTML='<h3>01　测试模组与轮日</h3><div class="row"><label>模组<select id="module" onchange="preset(this.value)">'+opts(sheet.modules,p.m)+'</select></label>'+
  '<label>剧本名<input id="title" value="'+esc(s.title)+'" oninput="draft.sec.title=this.value"></label>'+number('loops','轮数')+number('days','每轮天数')+
  sheet.switches.map(([key,title])=>'<label>'+esc(title)+'<select onchange="draft.pub.'+key+'=+this.value">'+opts([[0,'关闭'],[1,'开启']],p[key])+'</select></label>').join('')+'</div>'+
  '<h3>02　规则构成</h3>'+sheet.rules.map(r=>'<div class="editrow">'+esc(r.name)+select(r,'changeRule('+r.index+',this.value)')+'</div>').join('')+
  '<h3>03　角色、身份与初始区域</h3><p class="muted">规则提供　'+sheet.slots.map(esc).join('　')+'</p>'+
  sheet.cards.map((a,i)=>'<div class="editrow"><select onchange="person('+i+',this.value)">'+opts(sheet.people,a.name)+'</select>'+
   select(a.role,'changeRole('+i+',this.value)')+select(a.origin,'draft.sec.origins[draft.sec.roster['+i+']]=this.value')+
   '<button onclick="person('+i+')">移除</button></div>').join('')+
  '<div class="row"><select id="newPerson" aria-label="要添加的角色">'+opts(sheet.people)+'</select><button onclick="addPerson()">＋ 角色</button>'+
  '<button onclick="distribute()">按规则顺序填入身份</button> <small>覆盖当前分配，仍需校验角色限制</small></div>'+
  '<h3>04　事件日历</h3><small>日数 / 真实事件 / 当事人或版图 / 公开名称</small>'+
  sheet.calendar.map(e=>'<div class="editrow"><input type="number" min="1" value="'+e.day+'" onchange="eventDay('+e.day+',+this.value)">'+
   '<select onchange="eventName('+e.day+',this.value)">'+opts(sheet.events,e.event)+'</select>'+
   '<select aria-label="当事人或版图" onchange="draft.sec.events['+e.day+'][1]=this.value">'+opts(e.actors,e.actor)+'</select>'+
   '<input aria-label="公开名称" style="width:110px" value="'+esc(e.title)+'" oninput="draft.pub.calendar['+e.day+'][0]=this.value">'+
   '<button onclick="removeEvent('+e.day+')">移除</button></div>').join('')+
  '<div class="row"><select id="newEvent" aria-label="要添加的事件">'+opts(sheet.events)+'</select><button onclick="addEvent()">＋ 事件</button></div>'+
  '<h3>05　特殊附参</h3><small>按规则填写 JSON。b 暴徒数，t 转换卡，copy 复制对象，day 转校日，loop 神灵登场轮，territory 领地，limit 仙人限度，y2 备用 Y，added 追加身份。无附参时填 {}。</small>'+
  '<textarea id="extras" onchange="extra(this.value)">'+esc(JSON.stringify(s.extras))+'</textarea>'
}
function launch(){start(structuredClone(draft))}
